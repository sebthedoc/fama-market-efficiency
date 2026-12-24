"""Round-trip form on a solved transition path: exact chain-sequence test and certificates."""
import math
import numpy as np
from jbs_core import Econ, Transition


def path_objects(E, N, st, io):
    g = st['g']; gam = E.al2 * g[:-1] + io; gg = g[1:]
    phi = gg / gam; y = 1 - phi
    beta = np.sqrt(E.S * (gam - gg) / (gam * gg)); lam = y / beta
    th = 1 - y * (N - 1) / N
    eps = 2 * st['tau'] * beta / N
    return dict(g=g, gam=gam, gg=gg, phi=phi, y=y, lam=lam, th=th, eps=eps, z=beta / N)


def chain(kap):
    """Forward recursion h_1 = 1, h_{t+1} = 1 - kappa_t/h_t. Returns (min h, final h, ok)."""
    h = 1.0; hmin = 1.0
    for kk in kap:
        h = 1.0 - kk / h
        if h <= 0:
            return h, h, False
        hmin = min(hmin, h)
    kl = kap[-1]
    ok = kl <= 0.25 and h > (1 - math.sqrt(max(0.0, 1 - 4 * kl))) / 2   # constant tail stays positive
    return hmin, h, ok


def certificates(E, N, o):
    lam, th, phi, y, g, gg = o['lam'], o['th'], o['phi'], o['y'], o['g'], o['gg']
    c1 = E.c1
    kap = c1 * th[1:] ** 2 * lam[:-1] / (4 * lam[1:])
    rt = (c1 * lam[:-1] / lam[1:] - (2 - th[:-1] ** 2)).max()          # (RT) of the proposition
    wor = (4 * kap - 1).max()                                           # kappa_t <= 1/4
    gap = (c1 * th[1:] * phi[:-1] * gg[:-1] / gg[1:] - 1).max()         # g_{t+1} >= c1 th_{t+1} phi_t g_t
    ydrop = (E.q * (1 - y[:-1]) * th[1:] - (1 - y[1:])).max()           # primitive-free form (iota dropped)
    hmin, hend, ok = chain(kap)
    return dict(kap=kap, rt=rt, wor=wor, gap=gap, ydrop=ydrop, hmin=hmin, hend=hend, ok=ok)


def identity_residual(E, N, o):
    """kappa_t = th_{t+1}(phi_t - y_t/N - eps_t) / (4 phi_t (phi_{t+1} - eps_{t+1})) on a solution."""
    lam, th, phi, y, eps = o['lam'], o['th'], o['phi'], o['y'], o['eps']
    kap = E.c1 * th[1:] ** 2 * lam[:-1] / (4 * lam[1:])
    rhs = th[1:] * (phi[:-1] - y[:-1] / N - eps[:-1]) / (4 * phi[:-1] * (phi[1:] - eps[1:]))
    return np.max(np.abs(kap[:-2] / rhs[:-2] - 1))
