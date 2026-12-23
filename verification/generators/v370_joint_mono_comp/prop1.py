"""Proprietary desk, one insider (unobserved research): equilibrium, global check, floors."""
import math, json
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from jbs_core import Econ
from desks import GRID, econ
from marginal import parts, mc


def cap_value(E, e, Gam):
    """max_T A(1/(2T D)) Gam / D - k T."""
    if Gam <= 0:
        return 0.0
    f = lambda lt: -(E.riccati(1 / (2 * math.exp(lt) * E.D), e['lam'], e['th']) * Gam / E.D - E.k * math.exp(lt))
    r = minimize_scalar(f, bounds=(math.log(e['T']) - 12, math.log(e['T']) + 8), method='bounded',
                        options=dict(xatol=1e-10))
    return max(-r.fun, 0.0)


def candidates(E, n=200):
    smax = E.V0 - 2 * E.k
    ss = np.linspace(0.02, smax * 0.9999, n)
    fn = lambda s: parts(E, s, 1)[3] - mc(E, s)
    v = [fn(s) for s in ss]
    return [brentq(fn, ss[i], ss[i + 1], xtol=1e-14) for i in range(n - 1) if v[i] * v[i + 1] < 0]


def best_gain(E, s, ngrid=300):
    e = E.eq(s, 1)
    Gam0 = (1 - E.q) * e['gam'] + E.q * (e['lam'] ** 2 * E.al2 * E.S + E.iota(s))
    base = cap_value(E, e, Gam0) - E.chi * E.rho(s)
    best = -math.inf
    grid = np.concatenate([np.linspace(1e-3, E.V0, ngrid), np.linspace(0.97 * s, 1.03 * s, 61)])
    for si in grid:
        rh = 0.0 if si >= E.V0 else E.rho(si)
        val = cap_value(E, e, Gam0 - (1 - E.c1) * (si - s)) - E.chi * rh
        best = max(best, val - base)
    best = max(best, -base)          # inactivity
    return best, base, e


def row(sig, k, chi):
    E = econ(sig, k, chi)
    out = []
    for s in candidates(E):
        gain, u, e = best_gain(E, s)
        if gain < 1e-9 and u >= E.f:
            F, Fb = E.f, u
            VJ, VJb = E.floor(F), E.floor(Fb)
            H = E.Hrate(VJ)
            sJ = minimize_scalar(lambda x: -(E.Xi(VJ - x, H) - chi * E.rho(x)), bounds=(1e-9, VJ - 2 * k),
                                 method='bounded', options=dict(xatol=1e-12)).x
            V = e['V']
            out.append(dict(sig=sig, k=k, chi=chi, s=s, g=e['g'], V=V, u=u, VJ=VJ, VJb=VJb, sJ=float(sJ),
                            gJ=float(VJ - sJ), r=V / VJ, rb=V / VJb, s_club1=E.club(1)[0]))
    return dict(sig=sig, k=k, chi=chi, eq=out)


if __name__ == '__main__':
    rows = [row(*p) for p in GRID]
    for r in rows:
        print(r, flush=True)
    json.dump(rows, open('results_prop1.json', 'w'), indent=1)
