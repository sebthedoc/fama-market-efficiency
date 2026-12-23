"""Proprietary desks at fine batches (Delta=0.01): interval of symmetric equilibria,
global deviation check (finer: closed form; coarser and none: Kalman filter), free entry."""
import math, json, sys
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from jbs_core import Econ
from desks import GRID
from marginal import parts, mc
from dev import filt, Dev
from prop1 import cap_value


def econ(sig, k, chi, D=0.01):
    return Econ(a=.25, Sig=1, sig=sig, D=D, nu=.5, chi=chi, k=k, f=.01)


def Gamma(E, e, s):
    return (1 - E.q) * e['gam'] + E.q * (e['lam'] ** 2 * E.al2 * E.S + E.iota(s))


def fine_value(E, e, s, si):
    a2 = E.al2; K = 1 - s / (a2 * s + E.Q); c = E.c1; G0 = Gamma(E, e, s); lam = e['lam']; th = e['th']; phi = e['phi']
    z0 = e['bi']

    def gross(tau):
        A = E.riccati(tau, lam, th)
        ups = lam + tau - c * lam * lam * A
        z = th * (1 - 2 * c * lam * A) / (2 * ups)
        ph = th - lam * z
        B = (z / 2 + c * K * A * ph) / (1 - c * (1 - K) * ph)
        Ne = 0.5 - c * lam * (K * A + (1 - K) * B)
        return (A * G0 + (s - si) * Ne * Ne / ups) / E.D
    f = lambda lt: -(gross(1 / (2 * math.exp(lt) * E.D)) - E.k * math.exp(lt))
    r = minimize_scalar(f, bounds=(math.log(e['T']) - 5, math.log(e['T']) + 5), method='bounded', options=dict(xatol=1e-10))
    return -r.fun


def coarse_value(E, e, s, si):
    F, Sig, Pm, CovX, th = filt(E, e, s, si, tol=1e-13)
    P = Sig[0, 0]
    return cap_value(E, e, Gamma(E, e, s) - (1 - E.c1 * e['th'] ** 2) * P), P


def global_gain(E, s, N, nf=40, nc=14):
    e = E.eq(s, N)
    base = cap_value(E, e, Gamma(E, e, s)) - E.chi * E.rho(s)
    best = -math.inf
    for si in np.concatenate([s * (1 - np.geomspace(1e-3, 0.95, nf)), []]):
        best = max(best, fine_value(E, e, s, si) - E.chi * E.rho(si) - base)
    cs = np.concatenate([s + (E.V0 - s) * np.geomspace(2e-3, 0.97, nc)])
    for si in cs:
        best = max(best, coarse_value(E, e, s, si)[0] - E.chi * E.rho(si) - base)
    best = max(best, coarse_value(E, e, s, E.V0)[0] - base)       # no research at all
    return best, base


def ends(E, N, ns=60):
    """[s_lo, s_hi] solving G+ <= chi|rho'| <= L; None if empty."""
    if N == 1:
        fl = fp = lambda s: parts(E, s, 1)[3] - mc(E, s)
    else:
        fl = lambda s: parts(E, s, N)[3] - mc(E, s)
        fp = lambda s: parts(E, s, N)[2] - mc(E, s)
    smax = E.V0 - 2 * E.k
    ss = np.linspace(0.02, smax * 0.995, ns)

    def first(fn):
        v = fn(ss[0])
        for i in range(1, ns):
            w = fn(ss[i])
            if v < 0 <= w:
                return brentq(fn, ss[i - 1], ss[i], xtol=1e-12)
            v = w
        return None
    lo, hi = first(fl), first(fp)
    if lo is None or hi is None or lo > hi + 1e-9:
        return None
    return lo, hi


def point(sig, k, chi, Nmax=30):
    E = econ(sig, k, chi)
    tab = []
    for N in range(1, Nmax + 1):
        en = ends(E, N)
        if en is None:
            tab.append(None)
            break
        us = []
        for s in en:
            e = E.eq(s, N)
            us.append(e['oper'] / N - chi * E.rho(s))
        tab.append((en, us))
        if max(us) < E.f:
            break
    out = dict(sig=sig, k=k, chi=chi, none_at=(len(tab) if tab[-1] is None else None))
    for j, name in enumerate(('lo', 'hi')):
        N = 0
        for i, t in enumerate(tab):
            if t is None or t[1][j] < E.f:
                break
            N = i + 1
        if N == 0:
            out[name] = dict(N=0)
            continue
        s = tab[N - 1][0][j]
        e = E.eq(s, N)
        u = tab[N - 1][1][j]
        gain, _ = global_gain(E, s, N)
        F = N * E.f
        VJ, VJb = E.floor(F), E.floor(N * u)
        V = e['V']
        H = E.Hrate(VJ)
        sJ = minimize_scalar(lambda x: -(E.Xi(VJ - x, H) - chi * E.rho(x)), bounds=(1e-9, VJ - 2 * k),
                             method='bounded', options=dict(xatol=1e-12)).x
        out[name] = dict(N=N, s=s, g=e['g'], V=V, u=u, VJ=VJ, sJ=float(sJ), gJ=float(VJ - sJ), r=V / VJ, rb=V / VJb,
                         dev_gain=float(gain))
    return out


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'check':
        E = econ(1.0, 0.1, 0.02, D=0.1)
        e = E.eq(0.75, 4)
        for si in (0.5, 0.75, 1.2):
            v = fine_value(E, e, 0.75, si) if si <= 0.75 else coarse_value(E, e, 0.75, si)[0]
            print(si, v, Dev(E, e, 0.75, si).value()[0])
        sys.exit()
    rows = []
    for p in GRID:
        rows.append(point(*p))
        print(rows[-1], flush=True)
        json.dump(rows, open('results_prop_fine.json', 'w'), indent=1, default=float)
