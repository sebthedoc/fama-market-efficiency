"""Transition system of the batch economy as a planar map, in the normalisation iota = 1.

State at batch t: (gamma, y) with gamma the pre-trade gap variance and y the trade share.
Parameters P = (N, al2, q, chi): insiders, alpha^2, survival probability q, chi = 4 tau^2 S / N^2
(in units of iota). With phi = 1 - y, eta = y/(N phi), r = sqrt(chi y / gamma) / phi^{3/2},
psi = 1 - eta - r, the first-order and Bayes conditions give the forward map

    gamma' = al2 phi gamma + 1,   vth = al2 phi gamma / gamma',
    r'/((1 + eta')(1 - r')) = q vth phi r / psi          (unique y' in (0,1)),

defined where psi > 0. A solution of the transition system at cost parameter tau is an orbit
with psi_t > 0 for all t and inf y_t > 0. All arithmetic is floating point.
"""
import math
import numpy as np
from scipy.optimize import brentq


def quantities(P, gam, y):
    N, al2, q, chi = P
    phi = 1 - y
    eta = y / (N * phi)
    r = math.sqrt(chi * y / gam) / phi ** 1.5
    return phi, eta, r, 1 - eta - r


def fwd(P, gam, y):
    """One forward step, or None where psi <= 0."""
    N, al2, q, chi = P
    phi, eta, r, psi = quantities(P, gam, y)
    if psi <= 0:
        return None
    gp = al2 * phi * gam + 1.0
    R = q * (al2 * phi * gam / gp) * phi * r / psi
    k = math.sqrt(chi / gp)

    def f(yp):
        rp = k * math.sqrt(yp) / (1 - yp) ** 1.5
        return rp - R * (1 + yp / (N * (1 - yp))) * (1 - rp)
    return gp, brentq(f, 0.0, 1 - 1e-15, xtol=1e-17, rtol=1e-15, maxiter=300)


def inv(P, gp, yp):
    """Inverse step (gamma', y') -> (gamma, y); None if gamma' <= 1 or r' >= 1."""
    N, al2, q, chi = P
    g = (gp - 1.0) / al2
    if g <= 0:
        return None
    rp = math.sqrt(chi * yp / gp) / (1 - yp) ** 1.5
    if rp >= 1:
        return None
    C = rp / ((1 + yp / (N * (1 - yp))) * (1 - rp)) / (q * (gp - 1.0) / gp)
    k = math.sqrt(chi / g)

    def f(y):
        phi = 1 - y
        r = k * math.sqrt(y) / phi
        return phi * r - C * (1 - y / (N * phi) - r)
    y = brentq(f, 0.0, N / (N + 1.0), xtol=1e-17, rtol=1e-15, maxiter=300)
    return g / (1 - y), y


def step_data(P, s, s1):
    """All one-step objects between consecutive states s -> s1."""
    N, al2, q, chi = P
    phi, eta, r, psi = quantities(P, *s)
    phi1, eta1, r1, psi1 = quantities(P, *s1)
    vth = (s1[0] - 1.0) / s1[0]
    u1 = 1 + eta1
    rho = q * vth * phi * u1
    K = u1 * psi / (1 - r1)                       # 4 kappa_t
    return dict(phi=phi, eta=eta, r=r, psi=psi, phi1=phi1, eta1=eta1, r1=r1, psi1=psi1,
                vth=vth, u1=u1, rho=rho, K=K)


def stationary(P):
    """Stationary state (gamma*, y*) and the number of sign changes of y' - y on a grid."""
    N, al2, q, chi = P

    def psi_st(y):
        return quantities(P, 1.0 / (1 - al2 * (1 - y)), y)[3]

    def F(y):
        s = fwd(P, 1.0 / (1 - al2 * (1 - y)), y)
        return s[1] - y
    ym = N / (N + 1.0)
    if psi_st(ym * (1 - 1e-13)) > 0:
        yd = ym * (1 - 1e-13)
    else:
        yd = brentq(psi_st, 1e-300, ym * (1 - 1e-13), xtol=1e-300, rtol=1e-15) * (1 - 1e-13)
        while psi_st(yd) <= 0:
            yd *= (1 - 1e-12)
    grid = np.concatenate([yd * np.linspace(0, 1, 401)[1:-1], yd * (1 - np.logspace(-13, -2, 60))])
    grid.sort()
    v = np.array([F(float(y)) for y in grid])
    changes = int(np.sum(v[:-1] * v[1:] < 0))
    i = int(np.argmax(v > 0))
    ys = brentq(F, float(grid[i - 1]) if i > 0 else 1e-300, float(grid[i]), xtol=1e-300, rtol=1e-15)
    return (1.0 / (1 - al2 * (1 - ys)), ys), changes


def jacobian(P, gam, y):
    hg = 1e-6 * gam
    hy = 1e-6 * min(y, 1 - y)
    a = fwd(P, gam + hg, y); b = fwd(P, gam - hg, y); c = fwd(P, gam, y + hy); d = fwd(P, gam, y - hy)
    return np.array([[(a[0] - b[0]) / (2 * hg), (c[0] - d[0]) / (2 * hy)],
                     [(a[1] - b[1]) / (2 * hg), (c[1] - d[1]) / (2 * hy)]])


def manifold(P, nstart=4, maxsteps=3000, gmax=1e12, eps=1e-6):
    """Stable manifold of the stationary state by backward iteration from the stable eigenvector.
    Returns orbits in forward time order, the stationary state, the eigenvalues, the sign changes."""
    st, changes = stationary(P)
    gs, ys = st
    w, V = np.linalg.eig(jacobian(P, gs, ys))
    w = w.real
    i = int(np.argmin(np.abs(w)))
    mu = w[i]
    v = V[:, i].real
    orbits = []
    for sgn in (+1, -1):
        for j in range(nstart):
            s = eps * (abs(mu) ** (-j / nstart)) * sgn
            gam, y = gs + s * v[0], ys + s * v[1]
            orb = [(gam, y)]
            for _ in range(maxsteps):
                o = inv(P, gam, y)
                if o is None:
                    break
                gam, y = o
                orb.append((gam, y))
                if gam > gmax:
                    break
            orbits.append(orb[::-1])
    return orbits, st, w, changes


def chain_min(Ks):
    """Smallest pivot h_t of the tridiagonal test, h_1 = 1, h_{t+1} = 1 - kappa_t/h_t."""
    h = 1.0
    hm = 1.0
    for K in Ks:
        h = 1.0 - 0.25 * K / h
        if h <= 0:
            return h
        hm = min(hm, h)
    return hm


def exit_code(P, gam, y, ystar, steps=3000, ylow=1e-13):
    """+1: the orbit leaves through psi <= 0; -1: y falls below ylow, or is below y*/2 when the
    steps run out (near y = 0 the share decays like (alpha^2 q^2 vartheta)^t, slowly when alpha, q
    are close to 1); 0: undecided."""
    for _ in range(steps):
        s = fwd(P, gam, y)
        if s is None:
            return +1
        gam, y = s
        if y < ylow:
            return -1
    return -1 if y < 0.5 * ystar else 0


def shoot(P, gam1, ystar, steps=4000):
    """Bisection on y_1 for the admissible orbit from gamma_1 (survivors are classed by y against y*)."""
    N = P[0]

    def side(y1):
        gam, y = gam1, y1
        for _ in range(steps):
            s = fwd(P, gam, y)
            if s is None:
                return +1
            gam, y = s
            if y < 1e-13:
                return -1
        return +1 if y > ystar else -1
    lo, hi = 1e-13, N / (N + 1.0) * (1 - 1e-13)
    for _ in range(110):
        mid = 0.5 * (lo + hi)
        if side(mid) > 0:
            hi = mid
        else:
            lo = mid
        if hi - lo < 4e-16 * mid:
            break
    return 0.5 * (lo + hi)


def path_by_shooting(P, gam1, ystar, T, block=6):
    """First T states of the admissible orbit from gamma_1, re-shooting every `block` steps."""
    out = []
    gam = gam1
    while len(out) < T:
        y = shoot(P, gam, ystar)
        for _ in range(block):
            out.append((gam, y))
            s = fwd(P, gam, y)
            if s is None:
                raise RuntimeError('shot orbit left the admissible set')
            gam, y = s
    return out[:T]
