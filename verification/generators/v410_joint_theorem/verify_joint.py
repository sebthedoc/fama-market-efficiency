#!/usr/bin/env python3
"""Numerical verification of the joint information / entry / capacity model.

Usage:  python3 verify_joint.py | tee verify_joint.out
Exit status is nonzero if any check fails.
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys
import numpy as np
from numpy import sqrt
from scipy.linalg import solve_continuous_are, solve_continuous_lyapunov
from scipy.optimize import brentq, minimize, minimize_scalar
from mpmath import mp, mpf

mp.dps = 50
INF = float("inf")
SEED = 20261223

# ---------------------------------------------------------------- bookkeeping
CHECKS = {}
ORDER = []


def chk(name, resid, tol, info=""):
    """Record a check: passes iff every recorded residual is <= tol."""
    if name not in CHECKS:
        CHECKS[name] = dict(max=-INF, tol=tol, n=0, fail=0, worst="", first="")
        ORDER.append(name)
    c = CHECKS[name]
    resid = float(resid)
    c["n"] += 1
    bad = not (resid <= tol)          # NaN counts as failure
    if bad:
        c["fail"] += 1
        if not c["first"]:
            c["first"] = f"resid={resid:.6g} {info}"
    if np.isnan(resid) or resid > c["max"]:
        c["max"] = resid
        c["worst"] = info


def rel(x, y):
    return abs(x - y) / max(1.0, abs(x), abs(y))


# ---------------------------------------------------------------- primitives
class P:
    def __init__(self, Sig=1.0, sz=1.0, a=0.25, k=0.1, chi=0.02):
        self.Sig, self.sz, self.a, self.k, self.chi = map(float, (Sig, sz, a, k, chi))

    @property
    def kap(self):
        return 2 * self.k

    @property
    def V0(self):
        return self.Sig / (2 * self.a) if self.a > 0 else INF

    def A(self, v):
        return self.Sig - 2 * self.a * v

    def c(self, v):
        return self.sz * np.sqrt(self.A(v))

    def s(self, rho):
        return self.Sig / (self.a + np.sqrt(self.a ** 2 + rho * self.Sig))

    def rho(self, s):
        return self.A(s) / s ** 2

    def Psi(self, V, s):
        return self.c(V) * (1 - np.sqrt(self.kap / (V - s))) - self.chi * self.rho(s)

    def __repr__(self):
        return (f"Sig={self.Sig:.5g} sz={self.sz:.5g} a={self.a:.5g} "
                f"k={self.k:.5g} chi={self.chi:.5g}")


BENCH = P()


def lu(rng, lo, hi):
    return float(np.exp(rng.uniform(np.log(lo), np.log(hi))))


def draw(rng, a_zero_prob=0.0):
    a = 0.0 if rng.uniform() < a_zero_prob else lu(rng, 0.02, 1.0)
    return P(lu(rng, 0.3, 3), lu(rng, 0.3, 3), a, lu(rng, 0.005, 0.3), lu(rng, 0.001, 0.1))


def lyap(F, G):
    return solve_continuous_lyapunov(F, -G @ G.T)


def care_filter(F, Qn, H, R):
    """Stationary Kalman-Bucy error covariance for dz=F z dt+noise(Qn), dy=H z dt+noise(R)."""
    Pm = solve_continuous_are(F.T, H.T, Qn, np.array([[R]]))
    res = F @ Pm + Pm @ F.T + Qn - Pm @ H.T @ H @ Pm / R
    return Pm, np.abs(res).max() / max(1.0, np.abs(Qn).max())


# ================================================================ C1
def c1_one(p, rho, g, tag):
    s = p.s(rho)
    V = s + g
    cV = p.c(V)
    beta = cV / g
    lam = beta * g / p.sz ** 2
    a, sig, sz = p.a, p.Sig, p.sz
    info = f"[{tag} {p} rho={rho:.5g} g={g:.5g}]"
    gain = sqrt(rho) * s
    if a > 0:
        # state (mu, muhat, p), noises (Wmu, B, W)
        F = np.array([[-a, 0, 0],
                      [rho * s, -a - rho * s, 0],
                      [0, lam * beta, -a - lam * beta]])
        G = np.array([[sqrt(sig), 0, 0], [0, gain, 0], [0, 0, lam * sz]])
        C = lyap(F, G)
        e = np.array([1, 0, -1.0])
        v = np.array([0, 1, -1.0])
        u = np.array([1, -1, 0.0])
    else:
        # a=0: levels are not stationary; use (u, v) = (mu-muhat, muhat-p)
        F = np.array([[-rho * s, 0], [rho * s, -lam * beta]])
        G = np.array([[sqrt(sig), -gain, 0], [0, gain, -lam * sz]])
        C = lyap(F, G)
        e = np.array([1, 1.0])
        v = np.array([0, 1.0])
        u = np.array([1, 0.0])
    chk("C1(i) E(mu-p)^2 = s+g", rel(e @ C @ e, V), 1e-8, info)
    chk("C1(i) E(muhat-p)^2 = g", rel(v @ C @ v, g), 1e-8, info)
    chk("C1(i) E(mu-muhat)^2 = s", rel(u @ C @ u, s), 1e-8, info)
    chk("C1(i) E[x e] = c(V)", rel(beta * (v @ C @ e), cV), 1e-8, info)
    # (ii) Kalman-Bucy of (mu, muhat) through dQ~ = beta muhat dt + sz dW
    F2 = np.array([[-a, 0], [rho * s, -a - rho * s]])
    Qn = np.diag([sig, rho * s ** 2])
    H = np.array([[0.0, beta]])
    Pm, r = care_filter(F2, Qn, H, sz ** 2)
    K = (Pm @ H.T / sz ** 2).ravel()
    chk("C1(ii) ARE solver residual", r, 1e-8, info)
    chk("C1(ii) filtered var(mu) = s+g", rel(Pm[0, 0], V), 1e-7, info)
    chk("C1(ii) filter gain on mu = lambda", rel(K[0], lam), 1e-7, info)
    chk("C1(ii) filter gain on muhat = lambda", rel(K[1], lam), 1e-7, info)
    # (iii)
    T = cV / sqrt(p.kap * g)
    m = beta * (v @ C @ e)
    Ex2 = beta ** 2 * (v @ C @ v)
    prof = m - Ex2 / (2 * T) - p.k * T
    chk("C1(iii) profit = c(V)(1-sqrt(kap/g))", rel(prof, cV * (1 - sqrt(p.kap / g))), 1e-8, info)


def c1():
    rng = np.random.default_rng(SEED + 1)
    for rho, g in [(4, 0.5), (1, 0.3), (0.2, 0.25), (20, 1.0)]:
        c1_one(BENCH, rho, g, "bench")
    n = 0
    while n < 200:
        p = draw(rng, a_zero_prob=0.1)
        rho = lu(rng, 0.05, 30)
        s = p.s(rho)
        top = p.V0 - s if p.a > 0 else p.kap + 5.0
        if top <= p.kap * 1.02:
            continue
        g = p.kap + (top - p.kap) * rng.uniform(0.02, 0.95)
        c1_one(p, rho, g, f"rand{n}")
        n += 1


# ================================================================ C2
def c2():
    rng = np.random.default_rng(SEED + 2)
    count = {1: 0, 2: 0, 3: 0, 5: 0}
    premise = 0
    n = 0
    while n < 1200:
        p = BENCH if n < 200 else draw(rng, a_zero_prob=0.1)
        N = [1, 2, 3, 5][n % 4]
        rho = lu(rng, 0.05, 30)
        s = p.s(rho)
        b_i = np.array([lu(rng, 0.02, 3) for _ in range(N)]) / N
        b = b_i.sum()
        # positive root of b^2 g^2 + 2 a sz^2 g - sz^2 A(s) = 0 (stable form)
        lin = 2 * p.a * p.sz ** 2
        con = p.sz ** 2 * p.A(s)
        g = 2 * con / (lin + sqrt(lin ** 2 + 4 * b ** 2 * con))
        V = s + g
        m = b * g
        kap = p.kap
        if n % 2 == 0:       # capacities arbitrary
            T_i = np.array([lu(rng, 0.02, 20) for _ in range(N)])
        else:                # capacities near the individually optimal ones
            T_i = b_i * sqrt(g / kap) * np.exp(rng.normal(0, 0.3, N))
        T = T_i.sum()
        info = f"[{p} N={N} rho={rho:.5g} b_i={np.round(b_i,5).tolist()} T_i={np.round(T_i,5).tolist()} g={g:.5g}]"
        Pi0 = float(np.sum(b_i * g - b_i ** 2 * g / (2 * T_i) - p.k * T_i))
        cV = p.c(V)
        r = sqrt(kap / g)
        chk("C2 m = b g = c(V)", rel(m, cV), 1e-9, info)
        # independent Bayes-consistency check of the aggregate slope via ARE
        F2 = np.array([[-p.a, 0], [rho * s, -p.a - rho * s]])
        Pm, _ = care_filter(F2, np.diag([p.Sig, rho * s ** 2]), np.array([[0.0, b]]), p.sz ** 2)
        chk("C2 ARE var(mu) = s+g", rel(Pm[0, 0], V), 1e-7, info)
        ub = m - m ** 2 / (2 * T * g) - p.k * T
        scale = max(1.0, abs(Pi0))
        chk("C2 Pi0 <= m - m^2/(2Tg) - kT (unconditional)", (Pi0 - ub) / scale, 1e-10, info)
        br1 = (cV - m) * (1 - r)
        br2 = m ** 2 / (2 * T * g) + p.k * T - m * r
        br3 = float(np.sum(b_i ** 2 * g / (2 * T_i))) - m ** 2 / (2 * T * g)
        chk("C2 budget identity c(1-r)-Pi0 = sum of brackets", abs((cV * (1 - r) - Pi0) - (br1 + br2 + br3)) / scale, 1e-9, info)
        chk("C2 bracket2 >= 0 (AM-GM)", -br2 / scale, 1e-10, info)
        chk("C2 bracket3 >= 0 (Cauchy-Schwarz)", -br3 / scale, 1e-10, info)
        chk("C2 bracket1 = 0", abs(br1) / scale, 1e-9, info)
        chk("C2 (info) Pi0 <= c(V)(1-sqrt(kap/g)) holds unconditionally", (Pi0 - cV * (1 - r)) / scale, 1e-10, info)
        if Pi0 - p.chi * rho >= 0:
            premise += 1
            count[N] += 1
            chk("C2 implication: Pi0>=chi*rho => g>kappa", kap - g, -1e-15, info)
            chk("C2 implication: Pi0>=chi*rho => Pi0 <= c(V)(1-sqrt(kap/g))", (Pi0 - cV * (1 - r)) / scale, 1e-10, info)
        n += 1
    print(f"C2: {n} draws, premise Pi0>=chi*rho true in {premise} draws, by N: {count}")


# ================================================================ C3
def c3_one(p, rhos, b, T_rule, rng, tag):
    N = len(rhos)
    a, sig, sz = p.a, p.Sig, p.sz
    ss = np.array([p.s(r) for r in rhos])
    n = N + 1
    F = -a * np.eye(n)
    Qn = np.zeros((n, n))
    Qn[0, 0] = sig
    for i in range(N):
        F[i + 1, 0] = rhos[i] * ss[i]
        F[i + 1, i + 1] = -a - rhos[i] * ss[i]
        Qn[i + 1, i + 1] = rhos[i] * ss[i] ** 2
    H = np.concatenate([[0.0], b]).reshape(1, n)
    Pm, r = care_filter(F, Qn, H, sz ** 2)
    K = Pm @ H.T / sz ** 2
    info = f"[{tag} {p} rhos={np.round(rhos,5).tolist()} b={np.round(b,5).tolist()}]"
    chk("C3 ARE solver residual", r, 1e-8, info)
    M = lyap(F, K * sz)                       # Cov(E[z|Q])
    Z = lyap(F, np.sqrt(Qn))                  # Cov(z)
    chk("C3 Cov(z) = P + Cov(zhat)", np.abs(Z - Pm - M).max() / max(1, np.abs(Z).max()), 1e-7, info)
    V = Pm[0, 0]
    d = [np.eye(n)[i + 1] - np.eye(n)[0] for i in range(N)]
    m_i = np.array([b[i] * Pm[0, i + 1] for i in range(N)])
    Ex2 = np.array([b[i] ** 2 * (Pm[i + 1, i + 1] + d[i] @ M @ d[i]) for i in range(N)])
    # independent brute route: joint Lyapunov of (z, zhat), noises (state noise, W)
    Fj = np.block([[F, np.zeros((n, n))], [K @ H, F - K @ H]])
    Gj = np.block([[np.sqrt(Qn), np.zeros((n, 1))], [np.zeros((n, n)), K * sz]])
    C = lyap(Fj, Gj)
    e = np.zeros(2 * n)
    e[0], e[n] = 1, -1
    chk("C3 joint-system E e^2 = P00", rel(e @ C @ e, V), 1e-7, info)
    for i in range(N):
        v = np.zeros(2 * n)
        v[i + 1], v[n] = 1, -1
        chk("C3 joint-system E[x_i e] = b_i P0i", rel(b[i] * (v @ C @ e), m_i[i]), 1e-7, info)
        chk("C3 joint-system E x_i^2 matches", rel(b[i] ** 2 * (v @ C @ v), Ex2[i]), 1e-7, info)
    R = rhos.sum()
    G = V - p.s(R)
    m = m_i.sum()
    cV = p.c(V)
    chk("C3 V - s(R) >= 0", -G, 1e-10, info)
    chk("C3 m <= c(V)", m - cV, 1e-9, info)
    chk("C3 m^2 = sz^2 A(V) (and m = c(V))", max(rel(m ** 2, sz ** 2 * p.A(V)), rel(m, cV)), 1e-7, info)
    T_i = T_rule(Ex2)
    T = T_i.sum()
    Pi0 = float(np.sum(m_i - Ex2 / (2 * T_i) - p.k * T_i))
    info2 = info + f" T_i={np.round(T_i,5).tolist()} V={V:.6g} G={G:.6g} Pi0={Pi0:.6g}"
    ub = m - m ** 2 / (2 * T * G) - p.k * T
    chk("C3 Pi0 <= m - m^2/(2TG) - kT", (Pi0 - ub) / max(1, abs(Pi0)), 1e-9, info2)
    if Pi0 >= p.chi * R:
        chk("C3 Pi0>=chi R => G>kappa", p.kap - G, -1e-15, info2)
        if G > 0:
            chk("C3 Pi0>=chi R => chi R <= c(V)(1-sqrt(kap/G))",
                p.chi * R - cV * (1 - sqrt(p.kap / G)), 1e-9, info2)
        return True, N
    return False, N


def c3():
    rng = np.random.default_rng(SEED + 3)
    prem = {2: 0, 3: 0}
    for n in range(300):
        N = 2 + n % 2
        if n < 60:
            p = BENCH
        else:
            p = draw(rng)
        rhos = np.array([lu(rng, 0.05, 20) for _ in range(N)])
        b = np.array([lu(rng, 0.03, 4) for _ in range(N)])
        if n % 2 == 0 or n % 3 == 0:
            rule = lambda Ex2: np.sqrt(Ex2 / (2 * p.k)) * np.exp(rng.normal(0, 0.3, len(Ex2)))
        else:
            rule = lambda Ex2: np.array([lu(rng, 0.02, 20) for _ in Ex2])
        ok, _ = c3_one(p, rhos, b, rule, rng, f"draw{n}")
        prem[N] += ok
    print(f"C3: 300 draws, premise Pi0>=chi*R true in {sum(prem.values())} draws, by N: {prem}")
    # extra draws targeted at the premise (small k and chi), so the implication is well exercised
    extra = 0
    for n in range(600):
        N = 2 + n % 2
        a = lu(rng, 0.02, 0.5)
        p = P(lu(rng, 0.5, 3), lu(rng, 0.5, 3), a, lu(rng, 0.0005, 0.03), lu(rng, 1e-5, 3e-3))
        rhos = np.array([lu(rng, 0.05, 5) for _ in range(N)])
        b = np.array([lu(rng, 0.03, 1) for _ in range(N)])
        rule = lambda Ex2: np.sqrt(Ex2 / (2 * p.k))
        ok, _ = c3_one(p, rhos, b, rule, rng, f"extra{n}")
        extra += ok
    print(f"C3 extra targeted draws: 600, premise true in {extra}")


# ================================================================ C4
def c4():
    rng = np.random.default_rng(SEED + 4)
    gr = (mp.sqrt(5) - 1) / 2
    n_s_gt_g = 0
    for n in range(100):
        kap = mpf(lu(rng, 0.01, 3))
        theta = mpf(lu(rng, 0.001, 5))
        phi = mpf(rng.uniform(0, 0.9))
        info = f"[kap={float(kap):.6g} theta={float(theta):.6g} phi={float(phi):.6g}]"
        om = mp.cbrt(4 * kap * theta)
        s = (om + mp.sqrt(om ** 2 + 4 * (1 - phi) * theta)) / (2 * (1 - phi))
        g = kap * s ** 2 / om ** 2
        VJ = s + g
        h = lambda x: x + kap / (1 - phi - theta / x ** 2) ** 2
        slo = mp.sqrt(theta / (1 - phi))
        lo, hi = slo * (1 + mpf("1e-30")), h(2 * slo + 1) + 1
        x1, x2 = hi - gr * (hi - lo), lo + gr * (hi - lo)
        f1, f2 = h(x1), h(x2)
        for _ in range(220):
            if f1 < f2:
                hi, x2, f2 = x2, x1, f1
                x1 = hi - gr * (hi - lo)
                f1 = h(x1)
            else:
                lo, x1, f1 = x1, x2, f2
                x2 = lo + gr * (hi - lo)
                f2 = h(x2)
        sn = (lo + hi) / 2
        chk("C4 closed-form VJ = numeric min h(s)", abs(h(sn) - VJ) / VJ, 1e-20, info)
        chk("C4 closed-form s* = numeric argmin", abs(sn - s) / s, 1e-15, info)
        # reconstruct primitives
        Sig, sz, a = mpf(lu(rng, 0.3, 3)), mpf(lu(rng, 0.3, 3)), 0
        c = sz * mp.sqrt(Sig)
        chi = theta * c / Sig
        F = phi * c
        Psi = c * (1 - mp.sqrt(kap / (VJ - s))) - chi * Sig / s ** 2
        chk("C4 Psi(VJ,s*) = F", abs(Psi - F) / c, 1e-40, info)
        foc = c * mp.sqrt(kap) / (2 * g ** mpf("1.5")) - 2 * chi * Sig / s ** 3
        chk("C4 FOC c sqrt(kap)/(2 g^1.5) = 2 chi Sig/s^3", abs(foc) / (2 * chi * Sig / s ** 3), 1e-40, info)
        lhs = theta * (1 - phi) ** 3
        rhs = mpf(125) / 256 * kap ** 2
        n_s_gt_g += bool(s > g)
        chk("C4 boundary: (s*>g*) iff theta(1-phi)^3 > 125 kap^2/256", 0 if (s > g) == (lhs > rhs) else 1, 0, info)
        for fac in (mpf(1), 1 - mpf("1e-12"), 1 + mpf("1e-12")):
            th = fac * rhs / (1 - phi) ** 3
            o = mp.cbrt(4 * kap * th)
            ss = (o + mp.sqrt(o ** 2 + 4 * (1 - phi) * th)) / (2 * (1 - phi))
            gg = kap * ss ** 2 / o ** 2
            if fac == 1:
                chk("C4 boundary equality s* = g*", abs(ss - gg) / ss, 1e-40, info)
            else:
                chk("C4 boundary sides (1 +/- 1e-12)", 0 if (ss > gg) == (fac > 1) else 1, 0, info)
        lb = slo + kap / (1 - phi) ** 2
        chk("C4 superadditivity VJ > sqrt(theta/(1-phi)) + kap/(1-phi)^2", (lb - VJ) / VJ, -1e-30, info)
    print(f"C4: 100 draws, s*>g* in {n_s_gt_g}, s*<=g* in {100 - n_s_gt_g}")


# ================================================================ C5
def dPsi_ds(p, V, s):
    g = V - s
    return -p.c(V) * sqrt(p.kap) / (2 * g ** 1.5) + 2 * p.chi * (p.Sig - p.a * s) / s ** 3


def s_of_V(p, V):
    hi = V - p.kap
    if dPsi_ds(p, V, hi) >= 0:
        return hi
    lo = hi * 1e-3
    while dPsi_ds(p, V, lo) <= 0:
        lo *= 1e-2
    return brentq(lambda s: dPsi_ds(p, V, s), lo, hi, xtol=1e-300, rtol=1e-15, maxiter=500)


def Phi(p, V):
    return p.Psi(V, s_of_V(p, V))


def W1(p, s):
    d = np.cbrt(p.A(s)) - np.cbrt(4 * p.a * p.k)
    return p.sz * max(d, 0.0) ** 1.5 - p.chi * p.A(s) / s ** 2


def frontier_top(p):
    """(F_c, s_m, g_m, V_m) from the one-dimensional reduction; needs V0>kappa."""
    K = np.cbrt(4 * p.a * p.k)
    top = p.V0 - p.kap

    def dW(s):
        A = p.A(s)
        return (-p.sz * p.a * sqrt(max(np.cbrt(A) - K, 0.0)) / A ** (2 / 3)
                + 2 * p.chi * (p.Sig - p.a * s) / s ** 3)

    # W1 need NOT be concave: dW>0 again close to s=V0-kappa (where W1=-chi*4ak/s^2<0),
    # so bracket the global maximiser on a grid first and only then solve dW1=0.
    sg = np.concatenate([np.geomspace(top * 1e-9, top * 1e-3, 200)[:-1],
                         np.linspace(top * 1e-3, top * (1 - 1e-12), 3000)])
    wv = p.sz * np.maximum(np.cbrt(p.A(sg)) - K, 0) ** 1.5 - p.chi * p.A(sg) / sg ** 2
    i = int(wv.argmax())
    lo, hi = sg[max(i - 1, 0)], sg[min(i + 1, len(sg) - 1)]
    if dW(lo) > 0 and dW(hi) < 0:
        sm = brentq(dW, lo, hi, xtol=1e-300, rtol=1e-15, maxiter=500)
    else:
        sm = float(sg[i])      # supremum at the edge (only possible when F_c<=0)
    gm = (p.A(sm) * sqrt(p.kap) / (2 * p.a)) ** (2 / 3)
    return W1(p, sm), sm, gm, sm + gm


def VJ_of(p, F, top=None):
    """smallest V with Phi*(V)>=F -> (V, s, g); (inf,nan,nan) if infeasible."""
    Fc, sm, gm, Vm = top or frontier_top(p)
    if F > Fc + 1e-11 * max(1, abs(Fc)):
        return INF, np.nan, np.nan
    if F >= Phi(p, Vm) - 1e-13 * max(1, abs(Fc)):
        return Vm, sm, gm
    lo = p.kap + (Vm - p.kap) * 1e-3
    while Phi(p, lo) >= F:
        lo = p.kap + (lo - p.kap) * 0.1
    V = brentq(lambda v: Phi(p, v) - F, lo, Vm, xtol=1e-300, rtol=1e-15, maxiter=500)
    s = s_of_V(p, V)
    return V, s, V - s


def first_crossing(fun, lo, hi, n=4000):
    """smallest x in (lo,hi) with fun(x)>=0 (grid then bisect)."""
    xs = np.concatenate([np.geomspace(max(hi * 1e-12, 1e-300), hi * 1e-3, 500),
                         np.linspace(hi * 1e-3, hi, n)])
    xs = xs[(xs > lo)]
    prev = None
    for x in xs:
        if fun(x) >= 0:
            if prev is None:
                return x
            return brentq(fun, prev, x, xtol=1e-300, rtol=1e-15, maxiter=500)
        prev = x
    return INF


def V_I(p, F):
    hi = p.V0 * (1 - 1e-14)
    return first_crossing(lambda s: p.c(s) - p.chi * p.rho(s) - F, 0.0, hi)


def V_IV(p, F):
    f = lambda g: p.c(g) * (1 - sqrt(p.kap / g)) - F
    if F == 0:
        return p.kap
    gstar = (p.Sig * sqrt(p.kap) / (2 * p.a)) ** (2 / 3)   # maximiser of c(g)(1-r)
    if gstar <= p.kap or f(gstar) < 0:
        return INF
    return brentq(f, p.kap, gstar, xtol=1e-300, rtol=1e-15, maxiter=500)


def c5_one(p, Fs, tag, verbose=False):
    info = f"[{tag} {p}]"
    top = frontier_top(p)
    Fc, sm, gm, Vm = top
    # independent: max over V of Phi*(V)
    res = minimize_scalar(lambda v: -Phi(p, v), bounds=(p.kap * (1 + 1e-9), p.V0 * (1 - 1e-12)),
                          method="bounded", options={"xatol": 1e-12, "maxiter": 1000})
    grid = np.linspace(p.kap, p.V0, 402)[1:-1]
    gv = np.array([Phi(p, v) for v in grid])
    Fc2 = max(-res.fun, gv.max())
    chk("C5 F_c^J: max_(V,s) Psi = max_s W1(s)", rel(Fc, Fc2), 1e-7, info + f" W1:{Fc:.10g} Phi:{Fc2:.10g}")
    # grid max of W1 as independent guard on the root of dW1
    sg = np.linspace(0, p.V0 - p.kap, 4002)[1:-1]
    wg = max(W1(p, s) for s in sg)
    chk("C5 grid max W1 does not exceed root value", wg - Fc, 1e-9, info)
    # strict concavity of Psi in s (analytic second derivative and finite difference)
    for V in np.linspace(p.kap, p.V0, 12)[1:-1]:
        ss = np.linspace(0, V - p.kap, 22)[1:-1]
        for s in ss:
            g = V - s
            d2 = -0.75 * p.c(V) * sqrt(p.kap) * g ** -2.5 - p.chi * (6 * p.Sig - 4 * p.a * s) / s ** 4
            h = 1e-3 * min(s, g - p.kap)
            fd = (p.Psi(V, s + h) - 2 * p.Psi(V, s) + p.Psi(V, s - h)) / h ** 2
            chk("C5 d2Psi/ds2 < 0 (analytic)", d2, -1e-14, info + f" V={V:.5g} s={s:.5g}")
            noise = 1e-13 * (abs(p.Psi(V, s)) + p.c(V) + p.chi * p.Sig / s ** 2) / h ** 2
            chk("C5 d2Psi/ds2 finite difference agrees (rel.)", max(abs(fd - d2) - noise, 0) / abs(d2), 1e-3,
                info + f" V={V:.5g} s={s:.5g}")
    rows = []
    cbar = p.sz * sqrt(p.Sig)
    for F in Fs:
        V, s, g = VJ_of(p, F, top)
        vi, viv = V_I(p, F), V_IV(p, F)
        rows.append((F, V, s, g, vi, viv))
        if not np.isfinite(V):
            chk("C5 infeasible F confirmed on grid (Phi*<F)", gv.max() - F, 0.0, info + f" F={F}")
            continue
        inf_ = info + f" F={F:.6g} VJ={V:.8g}"
        chk("C5 Phi*(VJ) = F", abs(Phi(p, V) - F), 1e-9, inf_)
        below = grid[grid < V * (1 - 1e-9)]
        if len(below):
            chk("C5 VJ is the smallest (grid below has Phi*<F)", max(Phi(p, v) for v in below) - F, 1e-12, inf_)
        foc_l = p.c(V) * sqrt(p.kap) / (2 * g ** 1.5)
        foc_r = 2 * p.chi * (p.Sig - p.a * s) / s ** 3
        chk("C5 FOC at optimum", rel(foc_l, foc_r) if abs(g - p.kap) > 1e-12 else 1, 1e-8, inf_)
        lbx = p.s((cbar - F) / p.chi) + p.kap / (1 - F / cbar) ** 2
        chk("C5 explicit lower bound VJ >= s((cbar-F)/chi)+kap/(1-F/cbar)^2", (lbx - V) / V, 1e-10, inf_)
        chk("C5 superadditivity VJ > V_I + V_IV", (vi + viv - V) / V, -1e-12, inf_ + f" V_I={vi:.8g} V_IV={viv:.8g}")
        if verbose:
            print(f"   F={F:<10.6g} VJ={V:.10f} s_J={s:.10f} g_J={g:.10f} V_I={vi:.10f} V_IV={viv:.10f} "
                  f"V_I+V_IV={vi+viv:.10f} explicit_lb={lbx:.10f}")
    if verbose:
        for F, V, *_ , vi, viv in [(r[0], r[1], r[2], r[3], r[4], r[5]) for r in rows]:
            if not np.isfinite(V):
                print(f"   F={F:<10.6g} VJ=inf (F > F_c^J)  V_I={vi:.10f} V_IV={viv:.10f}")
    return top


def chi_c(p):
    K = np.cbrt(4 * p.a * p.k)
    top = p.V0 - p.kap
    f = lambda s: p.sz * s ** 2 * max(np.cbrt(p.A(s)) - K, 0) ** 1.5 / p.A(s)
    sg = np.linspace(0, top, 20001)[1:-1]
    vals = np.array([f(s) for s in sg])
    i = int(vals.argmax())
    res = minimize_scalar(lambda s: -f(s), bounds=(sg[max(i - 1, 0)], sg[min(i + 1, len(sg) - 1)]),
                          method="bounded", options={"xatol": 1e-13})
    return max(-res.fun, vals[i])


def c5():
    print("C5 benchmark frontier")
    p = BENCH
    top = c5_one(p, [0, 0.05, 0.1, 0.2, 0.3, 0.4], "bench", verbose=True)
    Fc, sm, gm, Vm = top
    cc = chi_c(p)
    print(f"   F_c^J={Fc:.12f} s_m={sm:.10f} g_m={gm:.10f} V_m={Vm:.10f}")
    print(f"   chi_c={cc:.12f}")
    for fac in (0.99, 1.01):
        q = P(p.Sig, p.sz, p.a, p.k, fac * cc)
        f = frontier_top(q)[0]
        print(f"   chi={fac}*chi_c: F_c^J={f:.6e}")
        chk("C5 F_c^J>0 iff chi<chi_c", 0 if (f > 0) == (fac < 1) else 1, 0, f"bench fac={fac} Fc={f}")
    rng = np.random.default_rng(SEED + 5)
    n = 0
    n_bound_cases = 0
    while n < 200:
        q = draw(rng)
        if q.V0 <= 2 * q.kap:
            continue
        cc = chi_c(q)
        for fac in (0.99, 1.01):
            qq = P(q.Sig, q.sz, q.a, q.k, fac * cc)
            f = frontier_top(qq)[0]
            chk("C5 F_c^J>0 iff chi<chi_c", 0 if (f > 0) == (fac < 1) else 1, 0, f"rand{n} {qq} Fc={f}")
        q = P(q.Sig, q.sz, q.a, q.k, cc * lu(rng, 0.01, 0.8))
        Fc = frontier_top(q)[0]
        assert Fc > 0
        c5_one(q, [0.0, Fc * rng.uniform(0.05, 0.5), Fc * rng.uniform(0.5, 0.98), Fc * 1.05], f"rand{n}")
        n += 1


# ================================================================ C6
def gap(p, Sh, N):
    a, kap = p.a, p.kap

    def f(g):
        q = (Sh - 2 * a * g) / g
        return sqrt(g / kap) - 1 - q / (2 * (N * a + (N - 1) * q))

    hi = Sh / (2 * a)
    return brentq(f, kap, hi * (1 - 1e-15) if N > 1 else hi, xtol=1e-300, rtol=8.9e-16, maxiter=500)


def pi_N(p, rho, N):
    """(pi_N, s, g, Sigma_hat) or None if Sigma_hat<=4ak."""
    s = p.s(rho)
    Sh = p.A(s)
    if not Sh > 4 * p.a * p.k * (1 + 1e-12):
        return None
    g = gap(p, Sh, N)
    b = p.sz * sqrt(max(Sh - 2 * p.a * g, 0)) / g
    return (b / N) * (g - sqrt(p.kap * g)), s, g, Sh


def best_response(p, rho, N, rng, tag):
    piN, s, g, Sh = pi_N(p, rho, N)
    a, sz, k, kap = p.a, p.sz, p.k, p.kap
    b = sz * sqrt(Sh - 2 * a * g) / g
    bi = b / N
    lam = b * g / sz ** 2
    Ti = bi * sqrt(g / kap)
    D = rho * s ** 2 + lam ** 2 * sz ** 2
    d = a + lam * (N - 1) * bi
    info = f"[{tag} {p} rho={rho:.5g} N={N} g={g:.5g} b_i={bi:.5g} T_i={Ti:.5g}]"

    def pay(z, T):
        U = D / (2 * (d + lam * z))
        return z * U - z * z * U / (2 * T) - k * T

    chk("C6 E y^2 = D/(2(d+lam b_i)) = g at equilibrium", rel(D / (2 * (d + lam * bi)), g), 1e-9, info)
    chk("C6 payoff at (b_i,T_i) = pi_N", abs(pay(bi, Ti) - piN) / piN, 1e-9, info)
    best, arg = -INF, None
    starts = [(1, 1), (0.1, 0.1), (10, 10), (0.2, 3), (3, 0.2), (0.01, 1)] + \
             [tuple(np.exp(rng.normal(0, 1.5, 2))) for _ in range(6)]
    for fz, fT in starts:
        x0 = np.log([bi * fz, Ti * fT])
        r = minimize(lambda x: -pay(*np.exp(np.clip(x, -60, 60))) / piN, x0, method="Nelder-Mead",
                     options={"xatol": 1e-11, "fatol": 1e-15, "maxiter": 6000, "maxfev": 12000})
        if -r.fun > best:
            best, arg = -r.fun, np.exp(r.x)
    # include the boundary (no trade, no capacity: payoff 0)
    chk("C6 best response value: max(z,T) = pi_N", abs(best - 1), 1e-8, info + f" best/pi={best:.10g} arg={arg}")
    chk("C6 best response argmax = (b_i,T_i)", max(abs(arg[0] / bi - 1), abs(arg[1] / Ti - 1)), 1e-3,
        info + f" arg={arg}")
    # LQ value for fixed T
    for T in (Ti, Ti * lu(rng, 0.1, 10)):
        h = ((T * lam + d) - sqrt(d * d + 2 * d * T * lam)) / (2 * T * lam ** 2)
        z = T * (1 - 2 * lam * h)
        z2 = (sqrt(d * d + 2 * d * T * lam) - d) / lam
        U = D / (2 * (d + lam * z2))
        lin = z2 * U * (1 - z2 / (2 * T))
        chk("C6 LQ z = T(1-2 lam h) = (sqrt(.)-d)/lam", abs(z - z2) / z2, 1e-7, info + f" T={T}")
        chk("C6 LQ h D = z U(z)(1-z/(2T))", abs(h * D - lin) / lin, 1e-7, info + f" T={T}")
        r = minimize_scalar(lambda x: -(pay(np.exp(x), T) + k * T) / lin,
                            bounds=(np.log(z2) - 8, np.log(z2) + 8), method="bounded",
                            options={"xatol": 1e-10})
        chk("C6 LQ h D = max_z of linear payoff", abs(-r.fun - 1), 1e-7, info + f" T={T}")


def max_W(p, N):
    """max over rho of N pi_N(rho) - chi rho over the active region; returns (W, rho)."""
    s_max = p.V0 - p.kap                    # Sigma_hat = 4ak
    rmin = p.rho(s_max)

    def W(x):
        rho = np.exp(x)
        r = pi_N(p, rho, N)
        return (N * r[0] if r else 0.0) - p.chi * rho

    # beyond rho_hi: W <= cbar - chi rho < -chi rmin
    rhi = (p.sz * sqrt(p.Sig)) / p.chi + 2 * rmin
    xs = np.linspace(np.log(rmin * (1 + 1e-9)), np.log(rhi), 1200)
    v = np.array([W(x) for x in xs])
    i = int(v.argmax())
    r = minimize_scalar(lambda x: -W(x), bounds=(xs[max(i - 1, 0)], xs[min(i + 1, len(xs) - 1)]),
                        method="bounded", options={"xatol": 1e-11})
    if -r.fun >= v[i]:
        return -r.fun, float(np.exp(r.x))
    return v[i], float(np.exp(xs[i]))


def club(p, label):
    top = frontier_top(p)
    Fc = top[0]
    print(f"\nC6 club table {label}: {p}  F_c^J={Fc:.12f} chi_c={chi_c(p):.12f}")
    W, _ = max_W(p, 1)
    chk("C6 max_rho W_1 = F_c^J", rel(W, Fc), 1e-9, f"[{p} W1={W} Fc={Fc}]")
    nbar, N = 0, 1
    while True:
        W, _ = max_W(p, N)
        if W > 0:
            nbar = N
            N += 1
            if N > 3000:
                chk("C6 N_bar finite (search cap 3000)", 1, 0, label)
                break
        else:
            break
    for M in range(nbar + 1, nbar + 3):
        chk("C6 W_N<=0 just above N_bar", max_W(p, M)[0], 0.0, f"[{p} N={M}]")
    print(f"   N_bar={nbar}")
    print("     N        rho_N          s            g_N          V*_N         u_N          VJ(N u_N)    "
          "gap=V*-VJ    VJ(N f), f=0.999u_N   max_W_N")
    prevV = None
    for N in range(1, nbar + 3):
        W, rho = max_W(p, N)
        u = max(0.0, W) / N
        if W <= 0:
            print(f"   {N:4d}  (not viable) max_rho W_N={W:.6e} at rho={rho:.6g}, u_N=0")
            continue
        piN, s, g, Sh = pi_N(p, rho, N)
        V = s + g
        VJ = VJ_of(p, N * u, top)[0]
        VJf = VJ_of(p, N * u * 0.999, top)[0]
        print(f"   {N:4d} {rho:12.7f} {s:12.8f} {g:12.8f} {V:12.8f} {u:12.6e} {VJ:12.8f} {V-VJ:12.4e} "
              f"{VJf:12.8f}  {W:12.6e}")
        info = f"[{p} N={N} V*={V:.10g} VJ={VJ:.10g}]"
        chk("C6 Psi(V*_N,s) = N u_N", abs(p.Psi(V, s) - N * u), 1e-9, info)
        chk("C6 V*_N >= VJ(N u_N)", VJ - V, 1e-7, info)
        chk("C6 V*_N >= VJ(N f), f<u_N", VJf - V, 0.0, info)
        if N == 1:
            chk("C6 equality at N=1: V*_1 = VJ(F_c^J)", abs(V - VJ) / V, 1e-6, info)
        else:
            chk("C6 strict gap for N>=2: V*_N > VJ(N u_N)", VJ - V, -1e-9, info)


def c6():
    rng = np.random.default_rng(SEED + 6)
    # best response
    for rho in (0.5, 4.0, 20.0):
        for N in (1, 2, 3, 5, 12, 40):
            best_response(BENCH, rho, N, rng, "bench")
    n = 0
    while n < 100:
        p = draw(rng)
        rho = lu(rng, 0.05, 30)
        if not p.A(p.s(rho)) > 4 * p.a * p.k * 1.3:
            continue
        best_response(p, rho, int(rng.integers(1, 11)), rng, f"rand{n}")
        n += 1
    # monotonicity and N=1 formula
    cases = [(BENCH, r) for r in (0.1, 0.5, 1, 4, 20, 200)]
    while len(cases) < 206:
        p = draw(rng)
        rho = lu(rng, 0.05, 30)
        if p.A(p.s(rho)) > 4 * p.a * p.k * 1.05:
            cases.append((p, rho))
    for p, rho in cases:
        Sh = p.A(p.s(rho))
        prev = None
        for N in range(1, 41):
            piN, s, g, _ = pi_N(p, rho, N)
            cV = p.c(s + g)
            info = f"[{p} rho={rho:.5g} N={N}]"
            chk("C6 N pi_N = c(V)(1-sqrt(kap/g))", abs(N * piN - cV * (1 - sqrt(p.kap / g))) / cV, 1e-9, info)
            chk("C6 g_N in (kappa, Sigma_hat/2a)", max(p.kap - g, g - Sh / (2 * p.a)), 0.0, info)
            if N == 1:
                chk("C6 g_1^3 = kappa (Sigma_hat/2a)^2",
                    abs(g ** 3 / (p.kap * (Sh / (2 * p.a)) ** 2) - 1), 1e-12, info)
            else:
                chk("C6 g_N strictly decreasing in N", (g - prev[0]) / prev[0], -1e-12, info)
                chk("C6 N pi_N strictly decreasing in N", (N * piN - prev[1]) / prev[1], -1e-12, info)
            prev = (g, N * piN)
    for chi in (0.005, 0.02, 0.05):
        club(P(1, 1, 0.25, 0.1, chi), f"chi={chi}")


# ================================================================ C7
def c7():
    p = BENCH
    rho, g = 4.0, 0.5
    s = p.s(rho)
    V = s + g
    cV = p.c(V)
    beta, lam = cV / g, cV / p.sz ** 2
    T = cV / sqrt(p.kap * g)
    dt, horizon, burn = 1e-3, 2000.0, 50.0
    npaths, seeds = 64, (11, 12, 13)
    nstep, nburn = int(round(horizon / dt)), int(round(burn / dt))
    sq = sqrt(dt)
    allV, allP = [], []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        mu, mh, pr = np.zeros(npaths), np.zeros(npaths), np.zeros(npaths)
        sV, sP, cnt = np.zeros(npaths), np.zeros(npaths), 0
        done = 0
        while done < nstep + nburn:
            blk = min(20000, nstep + nburn - done)
            Z = rng.standard_normal((blk, 3, npaths))
            for j in range(blk):
                x = beta * (mh - pr)
                e = mu - pr
                if done + j >= nburn:
                    sV += e * e
                    sP += x * e - x * x / (2 * T)
                    cnt += 1
                dWm, dB, dW = Z[j, 0] * sq, Z[j, 1] * sq, Z[j, 2] * sq
                dmu = -p.a * mu * dt + sqrt(p.Sig) * dWm
                dmh = -p.a * mh * dt + rho * s * (mu - mh) * dt + sqrt(rho) * s * dB
                dpr = -p.a * pr * dt + lam * (x * dt + p.sz * dW)
                mu += dmu
                mh += dmh
                pr += dpr
            done += blk
        allV.extend(sV / cnt)
        allP.extend(sP / cnt - p.k * T)
        print(f"C7 seed {seed}: V={np.mean(sV/cnt):.6f} profit={np.mean(sP/cnt)-p.k*T:.6f}", flush=True)
    for name, data, th in (("V", np.array(allV), V), ("profit", np.array(allP), cV * (1 - sqrt(p.kap / g)))):
        mean, se = data.mean(), data.std(ddof=1) / sqrt(len(data))
        z = abs(mean - th) / se
        rerr = abs(mean - th) / abs(th)
        print(f"C7 {name}: MC={mean:.6f} theory={th:.6f} SE={se:.2e} z={z:.2f} rel.err={rerr:.2e}")
        chk(f"C7 Monte Carlo {name} (min(z/3, relerr/2%) <= 1)", min(z / 3, rerr / 0.02), 1.0, f"z={z:.3f} rel={rerr:.4f}")


# ================================================================ main
def main():
    print(f"numpy {np.__version__}, seed base {SEED}, benchmark {BENCH}")
    for fn in (c1, c2, c3, c4, c5, c6, c7):
        print(f"\n--- running {fn.__name__.upper()} ---", flush=True)
        fn()
    print("\n=================== SUMMARY ===================")
    nf = 0
    for name in ORDER:
        c = CHECKS[name]
        ok = c["fail"] == 0
        nf += not ok
        print(f"{'PASS' if ok else 'FAIL'}  {name:<72s} max_resid={c['max']:.3e} tol={c['tol']:.1e} n={c['n']}"
              + ("" if ok else f" failures={c['fail']}"))
        if not ok:
            print(f"      first failure: {c['first']}")
            print(f"      worst case:    {c['worst']}")
    print(f"\n{len(ORDER)} checks, {len(ORDER) - nf} PASS, {nf} FAIL")
    print("(for one-sided inequality checks, max_resid is the signed violation: negative = slack)")
    sys.exit(1 if nf else 0)


if __name__ == "__main__":
    main()
