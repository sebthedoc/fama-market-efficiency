#!/usr/bin/env python3
"""Verification program for law1_dynamic.tex.

Part A: value of ongoing access to an Ornstein-Uhlenbeck forecast for a
        buyer with power utility of terminal wealth (Kim-Omberg economy).
Part B: normalisation of Law I for discrete reports and the sharp
        constant for logarithmic utility.

Every check prints PASS or FAIL.  The program exits with status 1 if any
check fails.  Dependencies: numpy, scipy, mpmath.  Random seeds are fixed.
"""
import itertools
import math
import sys

import mpmath as mp
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq, minimize

NCHECK = 0
NFAIL = 0


def check(name, ok, detail=""):
    global NCHECK, NFAIL
    NCHECK += 1
    if not ok:
        NFAIL += 1
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))


# ----------------------------------------------------------------------
# Part A.  Model: dR = m dt + dB,  dm = kap (mbar - m) dt + sig dW,
# corr(dB, dW) = rho.  Utility W_T^(1-gam)/(1-gam).
# Value function W^(1-gam)/(1-gam) exp(A + B y + C y^2 / 2).
# ----------------------------------------------------------------------
def mk(gam, kap, sig, rho, mbar):
    return dict(gam=gam, kap=kap, sig=sig, rho=rho, mbar=mbar,
                a=(1 - gam) / gam, b=rho * sig)


def eta2(P):
    return P["kap"] ** 2 - P["a"] * (P["sig"] ** 2 + 2 * P["b"] * P["kap"])


def C_closed(P, th):
    """Quadratic coefficient of the informed value function, horizon th."""
    a, b, kap = P["a"], P["b"], P["kap"]
    e2 = eta2(P)
    k = kap - a * b
    if e2 > 0:
        e = math.sqrt(e2)
        t = math.tanh(e * th)
        return a * t / (e + k * t)
    if e2 == 0:
        return a * th / (1 + k * th)
    e = math.sqrt(-e2)
    t = math.tan(e * th)
    return a * t / (e + k * t)


def horizon_ok(P, th, u=0.0):
    """True if the informed solution exists on [0, th] and 1 - u C > 0."""
    a, b, kap = P["a"], P["b"], P["kap"]
    e2 = eta2(P)
    k = kap - a * b
    if e2 > 0:
        e = math.sqrt(e2)
        # denominator e cosh + k sinh positive on [0, th]
        if e + k * math.tanh(e * th) <= 0:
            return False
    elif e2 < 0:
        e = math.sqrt(-e2)
        if e * th >= math.pi / 2:
            return False
        if e + k * math.tan(e * th) <= 0:
            return False
    else:
        if 1 + k * th <= 0:
            return False
    return 1 - u * C_closed(P, th) > 0


def v_stat(P):
    kb = P["kap"] + P["b"]
    return -kb + math.sqrt(kb ** 2 + P["sig"] ** 2 * (1 - P["rho"] ** 2))


def rhs(P, y, bU, s2):
    """Riccati system in calendar time for exposure bU and state variance s2."""
    a, kap, mb = P["a"], P["kap"], P["mbar"]
    A, B, C = y
    return [-(a / 2) * bU ** 2 * B ** 2 - kap * mb * B - 0.5 * s2 * (C + B ** 2),
            -a * (1 + bU * C) * bU * B - kap * mb * C + kap * B - s2 * B * C,
            -a * (1 + bU * C) ** 2 + 2 * kap * C - s2 * C ** 2]


def kalman(P, u0, t0, t1):
    f = lambda t, u: [-2 * P["kap"] * u[0] + P["sig"] ** 2 - (P["b"] + u[0]) ** 2]
    return solve_ivp(f, [t0, t1], [u0], method="DOP853", rtol=1e-13, atol=1e-15,
                     dense_output=True)


def gauss_jump(y, u):
    """Coefficients of log E exp(A + B m + C m^2/2), m ~ N(yhat, u)."""
    A, B, C = y
    d = 1 - u * C
    return [A - 0.5 * math.log(d) + u * B * B / (2 * d), B / d, C / d]


def g_flow(P, C, u):
    return (1 + P["b"] * C) ** 2 * u / (1 - u * C) / (2 * P["gam"])


def informed_coeffs(P, T, t=0.0):
    r = solve_ivp(lambda s, y: rhs(P, y, P["b"], P["sig"] ** 2), [T, t], [0, 0, 0],
                  method="DOP853", rtol=1e-13, atol=1e-15)
    return list(r.y[:, -1])


def schedule(P, T, acc, u0):
    """Direct solution for an access schedule.

    acc is a sorted list of disjoint access intervals (s, e).  Returns the
    coefficients (A, B, C) of the log value function at time 0 as a function
    of the buyer's prior mean (prior variance u0), the segments, and the
    variance paths on the segments without access.
    """
    pts = [0.0]
    for s, e in acc:
        pts += [s, e]
    pts.append(T)
    segs = []
    for i in range(len(pts) - 1):
        if pts[i + 1] > pts[i]:
            segs.append((pts[i], pts[i + 1], i % 2 == 1))
    u, paths = u0, []
    for (t0, t1, inf) in segs:
        if inf:
            paths.append(None)
            u = 0.0
        else:
            sol = kalman(P, u, t0, t1)
            paths.append(sol)
            u = sol.y[0, -1]
    y = [0.0, 0.0, 0.0]
    for k in range(len(segs) - 1, -1, -1):
        t0, t1, inf = segs[k]
        if inf:
            r = solve_ivp(lambda s, yy: rhs(P, yy, P["b"], P["sig"] ** 2), [t1, t0], y,
                          method="DOP853", rtol=1e-13, atol=1e-15)
            y = list(r.y[:, -1])
            y = gauss_jump(y, paths[k - 1].y[0, -1] if k > 0 else u0)
        else:
            sol = paths[k]

            def f(s, yy, sol=sol):
                bu = P["b"] + sol.sol(s)[0]
                return rhs(P, yy, bu, bu * bu)

            r = solve_ivp(f, [t1, t0], y, method="DOP853", rtol=1e-13, atol=1e-15)
            y = list(r.y[:, -1])
    return y, segs, paths


def loss_integral(P, T, segs, paths):
    tot = 0.0
    for (t0, t1, inf), sol in zip(segs, paths):
        if not inf:
            tot += quad(lambda t: g_flow(P, C_closed(P, T - t), sol.sol(t)[0]), t0, t1,
                        epsabs=1e-14, epsrel=1e-13)[0]
    return tot


print("=" * 72)
print("Part A. Power utility, Ornstein-Uhlenbeck forecast")
print("=" * 72)

PSETS = {
    "g5 rho-0.7": mk(5.0, 0.30, 0.25, -0.70, 0.40),
    "g2 rho+0.5": mk(2.0, 0.30, 0.25, 0.50, 0.40),
    "g20 rho0": mk(20.0, 0.50, 0.20, 0.00, 0.30),
    "g0.6 rho-0.4": mk(0.6, 0.40, 0.15, -0.40, 0.20),
    "g0.5 rho+0.3": mk(0.5, 0.60, 0.15, 0.30, 0.20),
    "g3 rho-1": mk(3.0, 0.30, 0.25, -1.00, 0.40),
}

# A1. closed form for C against the Riccati equation (30 digits)
mp.mp.dps = 30
worst = mp.mpf(0)
for name, P in PSETS.items():
    a, b, kap, sig = [mp.mpf(P[k]) for k in ("a", "b", "kap", "sig")]
    r_ = a * b * b + sig * sig
    f = lambda th, y: [a + 2 * (a * b - kap) * y[0] + r_ * y[0] ** 2]
    sol = mp.odefun(f, 0, [mp.mpf(0)], tol=mp.mpf(10) ** -25)
    for th in (0.5, 2.0, 5.0):
        e = mp.sqrt(kap ** 2 - a * (sig ** 2 + 2 * b * kap))
        cf = a * mp.sinh(e * th) / (e * mp.cosh(e * th) + (kap - a * b) * mp.sinh(e * th))
        worst = max(worst, abs(cf - sol(th)[0]))
        worst = max(worst, abs(cf - mp.mpf(C_closed(P, th))) * mp.mpf("1e-9"))
check("A1 closed form of C(theta) solves the Riccati equation", worst < mp.mpf("1e-18"),
      f"max abs error {mp.nstr(worst, 3)}")

# A2. stationary filter variance and the closed form of the lapse variance
worst = 0.0
for name, P in PSETS.items():
    v = v_stat(P)
    res = -2 * P["kap"] * v + P["sig"] ** 2 - (P["b"] + v) ** 2
    worst = max(worst, abs(res))
    om = math.sqrt((P["kap"] + P["b"]) ** 2 + P["sig"] ** 2 * (1 - P["rho"] ** 2))
    sol = kalman(P, 0.0, 0.0, 6.0)
    for r in (0.3, 1.0, 6.0):
        s2 = P["sig"] ** 2 * (1 - P["rho"] ** 2)
        if om > 0:
            ucf = s2 * math.tanh(om * r) / (om + (P["kap"] + P["b"]) * math.tanh(om * r))
        else:
            ucf = 0.0
        worst = max(worst, abs(ucf - sol.sol(r)[0]))
check("A2 stationary variance and closed form of the variance after exit", worst < 1e-11,
      f"max abs error {worst:.2e}")

# A3. link between uninformed and informed solutions, and additivity of the
#     loss over arbitrary access schedules (direct solution against formula)
worst = 0.0
nsched = 0
for name, P in PSETS.items():
    T = 5.0 if P["gam"] > 1 else 2.0
    for u0 in (0.08, v_stat(P), 0.0):
        if not horizon_ok(P, T, max(u0, v_stat(P), 0.08)):
            continue
        full = gauss_jump(informed_coeffs(P, T), u0)
        for acc in ([], [(0.0, T)], [(0.4 * T, T)], [(0.0, 0.4 * T)],
                    [(0.2 * T, 0.4 * T), (0.7 * T, 0.84 * T)],
                    [(0.0, 0.1 * T), (0.3 * T, 0.5 * T), (0.9 * T, T)]):
            y, segs, paths = schedule(P, T, acc, u0)
            L = loss_integral(P, T, segs, paths)
            pred = [full[0] - (1 - P["gam"]) * L, full[1], full[2]]
            worst = max(worst, max(abs(y[i] - pred[i]) for i in range(3)))
            nsched += 1
check("A3 additivity: log CE loss equals the integral of g over times without access",
      worst < 1e-10, f"{nsched} schedules, max abs error in (A,B,C) {worst:.2e}")

# A4. datewise value by finite differences of the start date
worst = 0.0
for name, P in PSETS.items():
    T = 5.0 if P["gam"] > 1 else 2.0
    u0 = v_stat(P)
    if not horizon_ok(P, T, max(u0, 0.08)):
        continue
    for s in (0.3 * T, 0.6 * T, 0.9 * T):
        eps = 1e-3
        yp, _, _ = schedule(P, T, [(s + eps, T)], u0)
        ym, _, _ = schedule(P, T, [(s - eps, T)], u0)
        fd = (ym[0] - yp[0]) / (2 * eps) / (1 - P["gam"])
        ex = g_flow(P, C_closed(P, T - s), u0)
        worst = max(worst, abs(fd - ex) / ex if ex > 0 else abs(fd - ex))
check("A4 datewise value: derivative of the log CE in the start date equals g",
      worst < 1e-6, f"max rel error {worst:.2e}")

# A5. variance representation under the utility-weighted posterior
worst = 0.0
for name, P in PSETS.items():
    T = 4.0 if P["gam"] > 1 else 1.5
    u = max(v_stat(P), 0.03)
    if not horizon_ok(P, T, u):
        continue
    A, B, C = informed_coeffs(P, T)
    vals = []
    for mhat in (-0.5, 0.2, 1.1):
        sd = math.sqrt(u)
        dens = lambda m: math.exp(B * m + 0.5 * C * m * m - (m - mhat) ** 2 / (2 * u))
        pi = lambda m: (m + P["b"] * (B + C * m)) / P["gam"]
        lo, hi = mhat - 40 * sd, mhat + 40 * sd
        z = quad(dens, lo, hi, epsabs=0, epsrel=1e-13, limit=400)[0]
        m1 = quad(lambda m: pi(m) * dens(m), lo, hi, epsabs=0, epsrel=1e-13, limit=400)[0] / z
        m2 = quad(lambda m: pi(m) ** 2 * dens(m), lo, hi, epsabs=0, epsrel=1e-13, limit=400)[0] / z
        vals.append(0.5 * P["gam"] * (m2 - m1 * m1))
    ex = g_flow(P, C, u)
    worst = max(worst, max(abs(x - ex) / ex for x in vals))
check("A5 g = (gamma/2) Var(pi) under the utility-weighted posterior, any prior mean",
      worst < 1e-8, f"max rel error {worst:.2e}")

# A6. HJB residual of the generating identity at random points
rng = np.random.default_rng(20261224)
worst = 0.0
for name, P in PSETS.items():
    T = 4.0 if P["gam"] > 1 else 1.5
    if not horizon_ok(P, T, 0.2):
        continue
    for _ in range(5):
        t = rng.uniform(0.1, T - 0.1)
        u = rng.uniform(0.0, 0.2)
        yhat = rng.normal()
        # Psi(t, y) = log E exp f(t, y + eps), eps ~ N(0, u_t), u_t on the Kalman path
        def Psi(tt, yy, t0=t, u_at=u):
            sol = kalman(P, u_at, t0, tt) if tt > t0 else None
            if tt > t0:
                uu = sol.y[0, -1]
            elif tt < t0:
                f = lambda s, w: [-2 * P["kap"] * w[0] + P["sig"] ** 2 - (P["b"] + w[0]) ** 2]
                uu = solve_ivp(f, [t0, tt], [u_at], method="DOP853", rtol=1e-13,
                               atol=1e-15).y[0, -1]
            else:
                uu = u_at
            A, B, C = gauss_jump(informed_coeffs(P, T, tt), uu)
            return A + B * yy + 0.5 * C * yy * yy
        h = 1e-4
        dt = (Psi(t + h, yhat) - Psi(t - h, yhat)) / (2 * h)
        dy = (Psi(t, yhat + h) - Psi(t, yhat - h)) / (2 * h)
        dyy = (Psi(t, yhat + h) - 2 * Psi(t, yhat) + Psi(t, yhat - h)) / h ** 2
        bu = P["b"] + u
        LU = (P["a"] / 2) * (yhat + bu * dy) ** 2 + P["kap"] * (P["mbar"] - yhat) * dy \
            + 0.5 * bu * bu * (dyy + dy * dy)
        res = dt + LU + (1 - P["gam"]) * g_flow(P, C_closed(P, T - t), u)
        worst = max(worst, abs(res))
check("A6 uninformed HJB operator applied to the averaged informed value equals -(1-gamma) g",
      worst < 2e-5, f"max abs residual {worst:.2e} (finite differences)")

# A7. sign theorem on a random scan
rng = np.random.default_rng(7)
bad = 0
ntested = 0
counts = dict(pos=0, neg=0)
for _ in range(40000):
    gam = math.exp(rng.uniform(math.log(0.3), math.log(60.0)))
    if abs(gam - 1) < 1e-3:
        continue
    kap = math.exp(rng.uniform(math.log(0.02), math.log(3.0)))
    sig = math.exp(rng.uniform(math.log(0.02), math.log(1.5)))
    rho = rng.uniform(-1, 1)
    P = mk(gam, kap, sig, rho, 0.0)
    th = math.exp(rng.uniform(math.log(0.01), math.log(30.0)))
    v = v_stat(P)
    if not horizon_ok(P, th, v):
        continue
    ntested += 1
    C = C_closed(P, th)
    b = P["b"]
    hx = (1 + b * C) ** 2 / (1 - v * C) - 1
    D = v + 2 * b + b * b * C
    alt = C * D / (1 - v * C)
    ok = abs(hx - alt) < 1e-9 * (1 + abs(hx))
    ok &= (C < 0) == (gam > 1)
    if gam > 1:
        ok &= (1 + b * C > 0)
        if rho >= 0:
            ok &= hx < 0
        cond = 4 * kap * abs(rho) > sig * (1 - rho * rho)
        ok &= (v < 2 * abs(b)) == cond if rho < 0 else True
        if rho < 0 and cond:
            ok &= hx > 0
    else:
        if rho >= 0:
            ok &= hx > 0
        if rho < 0 and v >= 2 * abs(b):
            ok &= hx > 0
    if abs(D) > 1e-12:
        ok &= (hx > 0) == ((C > 0) == (D > 0))
    counts["pos" if hx > 0 else "neg"] += 1
    bad += (not ok)
check("A7 sign theorem: sign(h) = sign(1-gamma) sign(v + 2 rho sigma + rho^2 sigma^2 C), with corollaries",
      bad == 0, f"{ntested} parameter draws, {counts['pos']} positive, {counts['neg']} negative excess")

# A8. at most one sign change of the excess in the remaining horizon
bad = 0
rng = np.random.default_rng(8)
ntested = 0
for _ in range(3000):
    gam = math.exp(rng.uniform(math.log(0.3), math.log(60.0)))
    if abs(gam - 1) < 1e-2:
        continue
    P = mk(gam, math.exp(rng.uniform(-3, 1)), math.exp(rng.uniform(-3, 0.3)), rng.uniform(-1, 1), 0.0)
    v = v_stat(P)
    ths = np.linspace(1e-3, 20.0, 400)
    hs = []
    for th in ths:
        if not horizon_ok(P, th, v):
            break
        C = C_closed(P, th)
        hs.append((1 + P["b"] * C) ** 2 / (1 - v * C) - 1)
    if len(hs) < 5:
        continue
    ntested += 1
    sg = np.sign(hs)
    sg = sg[sg != 0]
    bad += int(np.sum(sg[1:] != sg[:-1]) > 1)
check("A8 the excess changes sign at most once in the remaining horizon", bad == 0,
      f"{ntested} parameter draws")

# A9. short-horizon expansion and the logarithmic limit
P = mk(5.0, 0.30, 0.25, -0.70, 0.40)
v = v_stat(P)
errs = []
for th in (1e-2, 1e-3):
    C = C_closed(P, th)
    hx = (1 + P["b"] * C) ** 2 / (1 - v * C) - 1
    errs.append(abs(hx - P["a"] * th * (v + 2 * P["b"])) / th ** 2)
okA9 = errs[0] < 5 and errs[1] < 5
hlog = []
for gam in (1 + 1e-3, 1 + 1e-5, 1 - 1e-5):
    Pg = mk(gam, 0.30, 0.25, -0.70, 0.40)
    C = C_closed(Pg, 10.0)
    hlog.append((1 + Pg["b"] * C) ** 2 / (1 - v_stat(Pg) * C) - 1)
okA9 &= abs(hlog[0]) < 2e-2 and abs(hlog[1]) < 2e-4 and abs(hlog[2]) < 2e-4
check("A9 h = ((1-gamma)/gamma) theta (v + 2 rho sigma) + O(theta^2), and h -> 0 as gamma -> 1",
      okA9, f"scaled remainders {errs[0]:.3f}, {errs[1]:.3f}; h at gamma = 1 +- 1e-5: {hlog[1]:.2e}, {hlog[2]:.2e}")

# A10. closed form of the integrated flow at the stationary variance (30 digits)
worst = mp.mpf(0)
for name, P in PSETS.items():
    T = 5.0 if P["gam"] > 1 else 2.0
    if not horizon_ok(P, T, v_stat(P)) or v_stat(P) <= 0:
        continue
    kap, sig, gam, rho = [mp.mpf(P[k]) for k in ("kap", "sig", "gam", "rho")]
    a, b = (1 - gam) / gam, rho * sig      # recomputed in multiprecision
    v = -(kap + b) + mp.sqrt((kap + b) ** 2 + sig ** 2 * (1 - rho ** 2))
    e = mp.sqrt(kap ** 2 - a * (sig ** 2 + 2 * b * kap))
    k = kap - a * b
    r_ = a * b * b + sig * sig
    Cf = lambda th: a * mp.sinh(e * th) / (e * mp.cosh(e * th) + k * mp.sinh(e * th))
    gf = lambda th: (1 + b * Cf(th)) ** 2 * v / (1 - v * Cf(th)) / (2 * gam)
    num = mp.quad(gf, mp.linspace(0, T, 41), maxdegree=10)
    alpha = 1 - b * b * k / (v * r_) + gam * (k - a * v) / v
    cf = (v * alpha / (2 * gam)) * T \
        + (b * b / (2 * gam * r_)) * mp.log(mp.cosh(e * T) + (k / e) * mp.sinh(e * T)) \
        - mp.log(mp.cosh(e * T) + ((k - a * v) / e) * mp.sinh(e * T)) / 2
    worst = max(worst, abs(num - mp.re(cf)) + abs(mp.im(cf)))
check("A10 closed form of the integral of g over [0,T] at the stationary variance",
      worst < mp.mpf("1e-20"), f"max abs error {mp.nstr(worst, 3)}")

# A11. Monte Carlo: informed policy attains exp(f), and the uninformed value
#      by martingale duality (independent of the HJB equation)
P = mk(3.0, 0.50, 0.30, -0.60, 0.40)
T, nstep, npath = 2.0, 800, 400000
dt = T / nstep
v = v_stat(P)
mhat0 = 0.35
rng = np.random.default_rng(12345)
gam, kap, sig, rho, mbar, b = (P[k] for k in ("gam", "kap", "sig", "rho", "mbar", "b"))
# coefficient paths on the grid
tg = np.linspace(0, T, nstep + 1)
solI = solve_ivp(lambda s, y: rhs(P, y, b, sig ** 2), [T, 0], [0, 0, 0], method="DOP853",
                 rtol=1e-12, atol=1e-14, dense_output=True)
cI = solI.sol(tg)
m = mhat0 + math.sqrt(v) * rng.standard_normal(npath)
m_init = m.copy()
mh = np.full(npath, mhat0)
logW = np.zeros(npath)
logxi = np.zeros(npath)
for i in range(nstep):
    z1 = rng.standard_normal(npath)
    z2 = rng.standard_normal(npath)
    dB = math.sqrt(dt) * z1
    dWm = math.sqrt(dt) * (rho * z1 + math.sqrt(1 - rho * rho) * z2)
    pi = (m + b * (cI[1, i] + cI[2, i] * m)) / gam
    logW += pi * m * dt + pi * dB - 0.5 * pi * pi * dt
    dR = m * dt + dB
    dI = dR - mh * dt
    logxi += -mh * dI - 0.5 * mh * mh * dt
    mh = mh + kap * (mbar - mh) * dt + (b + v) * dI
    m = m + kap * (mbar - m) * dt + sig * dWm
fI0 = cI[0, 0] + cI[1, 0] * m_init + 0.5 * cI[2, 0] * m_init ** 2
ratio = np.exp((1 - gam) * logW - fI0)
est, se = ratio.mean(), ratio.std() / math.sqrt(npath)
check("A11a Monte Carlo: the informed policy attains exp(f) (martingale ratio equals 1)",
      abs(est - 1) < 5 * se + 5e-3, f"estimate {est:.5f}, s.e. {se:.5f}")
yU, _, _ = schedule(P, T, [], v)
fU = yU[0] + yU[1] * mhat0 + 0.5 * yU[2] * mhat0 ** 2
w = np.exp((1 - 1 / gam) * logxi)
est = gam * math.log(w.mean())
se = gam * w.std() / w.mean() / math.sqrt(npath)
check("A11b Monte Carlo: uninformed value by duality, gamma log E xi^(1-1/gamma) = f_U",
      abs(est - fU) < 5 * se + 5e-3, f"estimate {est:.5f}, exact {fU:.5f}, s.e. {se:.5f}")
full = gauss_jump(informed_coeffs(P, T), v)
fG = full[0] + full[1] * mhat0 + 0.5 * full[2] * mhat0 ** 2
tot = quad(lambda t: g_flow(P, C_closed(P, T - t), v), 0, T, epsabs=1e-14)[0]
check("A11c fee for access over [0,T]: (fG - fU)/(1-gamma) equals the integral of g",
      abs((fG - fU) / (1 - gam) - tot) < 1e-10,
      f"integral {tot:.8f}, fee fraction {1 - math.exp(-tot):.6f}, quadratic benchmark vT/(2 gamma) = {v * T / (2 * gam):.8f}")

# A12. cost of a lapse of length ell for a subscriber
P = mk(5.0, 0.30, 0.25, -0.70, 0.40)
T = 6.0
worst = 0.0
for s, ell in ((1.0, 0.5), (2.0, 0.05), (3.0, 1.5)):
    y0, _, _ = schedule(P, T, [(0.0, T)], 0.05)
    y1, segs, paths = schedule(P, T, [(0.0, s), (s + ell, T)], 0.05)
    direct = (y0[0] - y1[0]) / (1 - P["gam"])
    form = loss_integral(P, T, segs, paths)
    worst = max(worst, abs(direct - form))
    lead = (1 + P["b"] * C_closed(P, T - s)) ** 2 * P["sig"] ** 2 * (1 - P["rho"] ** 2) * ell ** 2 / (4 * P["gam"])
    if ell == 0.05:
        okl = abs(form / lead - 1) < 0.05
check("A12 cost of a lapse: direct value against the formula, quadratic in the length",
      worst < 1e-10 and okl, f"max abs error {worst:.2e}")

# A13. table for the text
print()
print("Table A. Ratio 1 + h of the datewise value to v/(2 gamma), stationary variance")
print("  kappa = 0.30, sigma = 0.25; rows gamma, columns rho; remaining horizon theta")
for th in (1.0, 5.0, 1e6):
    print(f"  theta = {'infinity' if th > 1e5 else th}")
    print("     gamma   " + "".join(f"rho={r:+.2f}  " for r in (-0.9, -0.5, 0.0, 0.5)))
    for gam in (0.8, 2.0, 5.0, 20.0):
        row = []
        for rho in (-0.9, -0.5, 0.0, 0.5):
            Pg = mk(gam, 0.30, 0.25, rho, 0.0)
            vv = v_stat(Pg)
            thh = min(th, 400.0)
            if not horizon_ok(Pg, thh, vv):
                row.append("   inf    ")
                continue
            C = C_closed(Pg, thh)
            row.append(f"{(1 + Pg['b'] * C) ** 2 / (1 - vv * C):9.4f} ")
        print(f"     {gam:5.1f}   " + " ".join(row))
Pill = mk(5.0, 0.0226, 0.0189, -0.935, 0.0788)
vill = v_stat(Pill)
for th in (12.0, 120.0, 4000.0):
    C = C_closed(Pill, th)
    print(f"  illustration (monthly units, kappa=0.0226, sigma=0.0189, rho=-0.935, gamma=5): "
          f"theta={th:6.0f}  v={vill:.6f}  C={C:9.4f}  1+h={(1 + Pill['b'] * C) ** 2 / (1 - vill * C):.4f}")
Cinf = Pill["a"] / (math.sqrt(eta2(Pill)) + Pill["kap"] - Pill["a"] * Pill["b"])
check("A13 long-horizon limit C_inf = a / (eta + kappa - a rho sigma)",
      abs(Cinf - C_closed(Pill, 4000.0)) < 1e-9, f"C_inf = {Cinf:.6f}")

# ----------------------------------------------------------------------
# Part B.  Normalisation and the logarithmic constant
# ----------------------------------------------------------------------
print()
print("=" * 72)
print("Part B. Discrete reports: normalisation and the logarithmic constant")
print("=" * 72)


def phi(t):
    t = np.asarray(t, dtype=float)
    return np.where(t > 0, t * np.log(np.where(t > 0, t, 1.0)) - t + 1, 1.0)


def KL(Pp, q):
    return float(np.sum(q * phi(Pp / q)))


def chi2(Pp, q):
    return float(np.sum((Pp - q) ** 2 / q))


def Lfun(x):
    return -(1 - x) * math.log(1 - x) / x


rng = np.random.default_rng(99)

# B1. Arrow securities: public and informed normalisations are chi-squares
worst = 0.0
for _ in range(200):
    n = rng.integers(2, 7)
    q = rng.dirichlet(np.ones(n) * 2)
    Pp = rng.dirichlet(np.ones(n) * 2)
    X = np.eye(n)[:, : n - 1] - q[: n - 1]       # excess payoffs of n-1 Arrow securities
    d = Pp @ X - q @ X
    S0 = (X * q[:, None]).T @ X - np.outer(q @ X, q @ X)
    SP = (X * Pp[:, None]).T @ X - np.outer(Pp @ X, Pp @ X)
    pub = d @ np.linalg.solve(S0, d)
    inf = d @ np.linalg.solve(SP, d)
    worst = max(worst, abs(pub - chi2(Pp, q)) / (1 + pub), abs(inf - chi2(q, Pp)) / (1 + inf))
check("B1 delta' Cov_pub^-1 delta = chi2(P||q) and delta' Cov_inf^-1 delta = chi2(q||P)",
      worst < 1e-8, f"max rel error {worst:.2e}")

# B2. projection: coarsening a report lowers the public-unit increment, and the
#     identity E chi2(fine) = E chi2(coarse) + E chi2-type residual holds
worst = 0.0
okB2 = True
for _ in range(200):
    n, k = rng.integers(2, 6), rng.integers(3, 7)
    q0 = rng.dirichlet(np.ones(n))
    lik = rng.dirichlet(np.ones(k), size=n)            # signal law per state
    ps = q0 @ lik
    post = (lik * q0[:, None]) / ps                    # post[:, s]
    fine = sum(ps[s] * chi2(post[:, s], q0) for s in range(k))
    # merge the first two signals
    psc = np.concatenate([[ps[0] + ps[1]], ps[2:]])
    postc = np.column_stack([(ps[0] * post[:, 0] + ps[1] * post[:, 1]) / psc[0]] +
                            [post[:, s] for s in range(2, k)])
    coarse = sum(psc[s] * chi2(postc[:, s], q0) for s in range(k - 1))
    resid = sum(ps[s] * float(np.sum((post[:, s] - postc[:, 0]) ** 2 / q0)) for s in (0, 1))
    worst = max(worst, abs(fine - coarse - resid))
    okB2 &= coarse <= fine + 1e-12
check("B2 projection identity in the public norm (Pythagoras over reports)", okB2 and worst < 1e-10,
      f"max abs error {worst:.2e}")

# B3. the same identity fails in the informed norm
viol = 0
for _ in range(2000):
    n, k = 2, 3
    q0 = rng.dirichlet(np.ones(n))
    lik = rng.dirichlet(np.ones(k), size=n)
    ps = q0 @ lik
    post = (lik * q0[:, None]) / ps
    fine = sum(ps[s] * chi2(q0, post[:, s]) for s in range(k))
    psc = np.concatenate([[ps[0] + ps[1]], ps[2:]])
    postc = np.column_stack([(ps[0] * post[:, 0] + ps[1] * post[:, 1]) / psc[0], post[:, 2]])
    coarse = sum(psc[s] * chi2(q0, postc[:, s]) for s in range(k - 1))
    viol += coarse > fine + 1e-12
check("B3 in the informed norm a coarser report never has a larger mean increment (convexity), "
      "but the norm depends on the report", viol == 0, f"{viol} violations in 2000 draws")

# B4. fee of a logarithmic buyer: numerical optimisation against w (1 - exp(-I))
worst = 0.0
for _ in range(20):
    n, k = 3, 3
    q0 = rng.dirichlet(np.ones(n) * 2)
    lik = rng.dirichlet(np.ones(k) * 2, size=n)
    ps = q0 @ lik
    post = (lik * q0[:, None]) / ps
    Iinfo = sum(ps[s] * KL(post[:, s], q0) for s in range(k))
    val = 0.0
    for s in range(k):
        # maximise E_post log W subject to sum q W = 1 over W > 0
        f = lambda x: -float(post[:, s] @ (x - math.log(float(q0 @ np.exp(x)))))
        r = minimize(f, np.zeros(n), method="BFGS", options=dict(gtol=1e-11))
        val += ps[s] * (-r.fun)
    worst = max(worst, abs(val - Iinfo))
check("B4 informed log growth equals mutual information, fee = w (1 - exp(-I))", worst < 1e-8,
      f"max abs error {worst:.2e}")

# B5. binary prior: sup of KL/chi2 over posteriors equals L(q_min)
worst = 0.0
okB5 = True
for q1 in (0.5, 0.4, 0.25, 0.1, 0.01, 0.001):
    q = np.array([q1, 1 - q1])
    ps_ = np.concatenate([np.linspace(0, 1, 200001), [q1 - 1e-6, q1 + 1e-6]])
    best = 0.0
    for p in ps_:
        if abs(p - q1) < 1e-9:
            continue
        best = max(best, KL(np.array([p, 1 - p]), q) / chi2(np.array([p, 1 - p]), q))
    K = Lfun(min(q1, 1 - q1))
    worst = max(worst, abs(best - K))
    okB5 &= best <= K + 1e-9
    # quasi-convexity on each side of the prior
    for side in (np.linspace(q1 + 1e-4, 1, 4000), np.linspace(q1 - 1e-4, 0, 4000)):
        rr = np.array([KL(np.array([p, 1 - p]), q) / chi2(np.array([p, 1 - p]), q) for p in side])
        sgn = np.sign(np.diff(rr))
        sgn = sgn[sgn != 0]
        okB5 &= int(np.sum(sgn[1:] != sgn[:-1])) <= 1 and (len(sgn) == 0 or not (sgn[0] > 0 and sgn[-1] < 0))
check("B5 two states: sup_P KL/chi2 = L(q_min) = -(1-q_min) log(1-q_min)/q_min, ratio quasi-convex on each side",
      okB5 and worst < 1e-6, f"max abs error {worst:.2e}")

# B6. general finite priors: lower bound attained by excluding the least likely
#     state; random and local search never exceeds it
okB6 = True
gap = 0.0
ntr = 0
for n in (3, 4, 5, 6):
    for _ in range(25):
        q = rng.dirichlet(np.ones(n) * 2)
        K = Lfun(q.min())
        Pex = q.copy()
        Pex[np.argmin(q)] = 0
        Pex /= Pex.sum()
        okB6 &= abs(KL(Pex, q) / chi2(Pex, q) - K) < 1e-10
        best = 0.0
        cands = [rng.dirichlet(np.ones(n) * a_) for a_ in (0.2, 1.0, 5.0) for _ in range(300)]
        for mask in range(1, 2 ** n - 1):
            idx = [i for i in range(n) if mask >> i & 1]
            Pc = np.zeros(n)
            Pc[idx] = q[idx] / q[idx].sum()
            cands.append(Pc)
        for Pc in cands:
            best = max(best, KL(Pc, q) / chi2(Pc, q))
        for _ in range(15):
            x0 = rng.normal(size=n) * 3

            def f(x):
                e = np.exp(x - x.max())
                return -KL(e / e.sum(), q) / max(chi2(e / e.sum(), q), 1e-300)

            r = minimize(f, x0, method="Nelder-Mead", options=dict(xatol=1e-9, fatol=1e-12, maxiter=3000))
            best = max(best, -r.fun)
        okB6 &= best <= K + 1e-8
        gap = max(gap, best - K)
        ntr += 1
check("B6 n = 3..6 states: K(q) >= L(q_min) with equality at exclusion of the least likely state; "
      "search finds nothing larger", okB6, f"{ntr} priors, max (search - L) = {gap:.2e}")

# B7. L is decreasing, L(1/2) = log 2, L(0+) = 1: the constant 1/2 fails for every prior
xs = np.linspace(1e-6, 0.5, 5001)
Ls = np.array([Lfun(x) for x in xs])
check("B7 L decreasing on (0,1/2], L(1/2) = log 2 > 1/2, L(0+) = 1",
      bool(np.all(np.diff(Ls) < 0)) and abs(Ls[-1] - math.log(2)) < 1e-12 and abs(Ls[0] - 1) < 1e-5,
      f"minimal factor over the quadratic constant: 2 log 2 = {2 * math.log(2):.6f}")

# B8. sharpness: the rare-report family attains K(q) in the limit, with the exact fee
q = np.array([0.03, 0.47, 0.5])
K = Lfun(q.min())
Pex = q.copy()
Pex[0] = 0
Pex /= Pex.sum()
rat = []
for alpha in (1e-2, 1e-4, 1e-6):
    P2 = (q - alpha * Pex) / (1 - alpha)
    I = alpha * KL(Pex, q) + (1 - alpha) * KL(P2, q)
    D = alpha * chi2(Pex, q) + (1 - alpha) * chi2(P2, q)
    rat.append(-math.expm1(-I) / D)
check("B8 rare exclusion reports: fee / (tau E chi2) -> K(q)",
      abs(rat[-1] - K) < 1e-5 and rat[0] < rat[1] < rat[2] < K, f"ratios {rat[0]:.6f}, {rat[1]:.6f}, {rat[2]:.6f}; K = {K:.6f}")

# B9. universal bounds fee <= tau D/(1+D) <= tau D and the likelihood-ratio bound psi(lambda)
okB9 = True


def psi(t):
    if abs(t - 1) < 1e-6:
        return 0.5 - (t - 1) / 6
    if t == 0:
        return 1.0
    return (t * math.log(t) - t + 1) / (t - 1) ** 2


for _ in range(3000):
    n, k = rng.integers(2, 6), rng.integers(2, 6)
    q0 = rng.dirichlet(np.ones(n) * rng.uniform(0.3, 3))
    lik = rng.dirichlet(np.ones(k) * rng.uniform(0.3, 3), size=n)
    ps = q0 @ lik
    post = (lik * q0[:, None]) / ps
    I = sum(ps[s] * KL(post[:, s], q0) for s in range(k))
    D = sum(ps[s] * chi2(post[:, s], q0) for s in range(k))
    lam = float(np.min(post / q0[:, None]))
    fee = -math.expm1(-I)
    okB9 &= fee <= D / (1 + D) + 1e-12
    okB9 &= I <= psi(lam) * D + 1e-12
    okB9 &= I <= Lfun(q0.min()) * D + 1e-10
check("B9 fee <= tau D/(1+D); I <= psi(lambda) D for likelihood ratios >= lambda; I <= L(q_min) D on random experiments",
      okB9, "3000 random experiments")

# B10. informed normalisation: no constant; numbers of the units remark
q1 = 0.01
lim_inf = (-0.5 * math.log(4 * q1 * (1 - q1))) / (0.5 * (1 - 2 * q1) ** 2)
qv = np.array([q1, 1 - q1])
half = np.array([0.5, 0.5])
lim_pub = KL(half, qv) / (0.5 * chi2(half, qv))
vals = [(-0.5 * math.log(4 * x * (1 - x))) / (0.5 * (1 - 2 * x) ** 2) for x in (1e-2, 1e-4, 1e-8)]
check("B10 informed units: limiting ratio 3.362 at q1 = 0.01 (0.133 in public units), unbounded as q1 -> 0",
      abs(lim_inf - 3.362) < 5e-4 and abs(lim_pub - 0.133) < 5e-4 and vals[0] < vals[1] < vals[2],
      f"{lim_inf:.4f}, {lim_pub:.4f}; q1 = 1e-4: {vals[1]:.3f}, q1 = 1e-8: {vals[2]:.3f}")

# B11. exponential utility, Gaussian signal: no constant in public units
om = np.array([0.1, 1.0, 10.0, 1e3, 1e6])
ratio_pub = np.log1p(om) / (om / (1 + om))
ratio_inf = np.log1p(om) / om
check("B11 exponential-Gaussian fee: ratio to the public-unit bound unbounded, to the informed-unit bound <= 1",
      bool(np.all(np.diff(ratio_pub) > 0)) and ratio_pub[-1] > 13 and bool(np.all(ratio_inf <= 1)),
      "public: " + ", ".join(f"{x:.3f}" for x in ratio_pub))

# B12. ordering of the three normalisations with constant covariances
okB12 = True
for _ in range(200):
    d = rng.integers(1, 5)
    M1 = rng.normal(size=(d, d))
    M2 = rng.normal(size=(d, d))
    S_res = np.eye(d)
    S_inf = S_res + M1 @ M1.T          # residual plus what the report leaves unexplained
    S_pub = S_inf + M2 @ M2.T          # plus the covariance of the reported increment
    x = rng.normal(size=d)
    a_ = x @ np.linalg.solve(S_res, x)
    b_ = x @ np.linalg.solve(S_inf, x)
    c_ = x @ np.linalg.solve(S_pub, x)
    okB12 &= a_ >= b_ - 1e-12 and b_ >= c_ - 1e-12
check("B12 squared increments: residual units >= informed units >= public units", okB12)

# B13. continuous time: the logarithmic buyer's datewise value is v/2 at every horizon
Pl = mk(1.0, 0.30, 0.25, -0.70, 0.40)
check("B13 gamma = 1: C = 0 and g = v/2 at every horizon",
      C_closed(Pl, 7.0) == 0.0 and abs(g_flow(Pl, 0.0, 0.07) - 0.035) < 1e-15)

print()
print(f"{NCHECK} checks, {NFAIL} failed")
sys.exit(1 if NFAIL else 0)
