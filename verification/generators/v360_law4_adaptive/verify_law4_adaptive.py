#!/usr/bin/env python3
"""Numerical verification for law4_adaptive.tex (privately adaptive rented capacity).

Run:  python3 verify_law4_adaptive.py            (about 5 minutes, 4 worker processes)
      python3 verify_law4_adaptive.py --quick    (closed-form checks only)

Sections
  A  best response with capacity on demand against a frozen linear price rule
     (free boundary, verification inequalities, penalised policies, Monte Carlo)
  B  score profiles for a = 0 under exact Bayesian pricing
     (variational inequality, output theorem, grid filter, re-entry)
  C  a > 0: thresholds, universal collapse bound, Gaussianisation of
     deterministic-shape profiles, threshold profiles under the exact filter
Every check prints PASS or FAIL; the script exits with status 1 if any check fails.
Checks marked [num] report a Monte Carlo or filter estimate and are evidence,
not proof; their tolerances are stated in the line that is printed.
"""
import sys
import math
import numpy as np
from scipy import integrate, optimize, special
from multiprocessing import Pool

from nlfilter import run_filter, phi_soft, phi_lin

WORKERS = 4
FAILS = []


def check(name, ok, detail=""):
    tag = "PASS" if ok else "FAIL"
    if not ok:
        FAILS.append(name)
    print(f"  [{tag}] {name}  {detail}", flush=True)


# ----------------------------------------------------------------------------
# benchmark
S, SZ, A, K = 1.0, 1.0, 0.25, 0.10
KAP = math.sqrt(2 * K)          # cost of capacity on demand: kappa*|x|
C0 = SZ * math.sqrt(S)
V0 = S / (2 * A)


def cfun(V, a=A):
    return SZ * math.sqrt(max(S - 2 * a * V, 0.0))


def Phi(V, k, a=A):
    return cfun(V, a) * (1 - math.sqrt(2 * k / V))


def fold(k, a=A):
    """peak variance and threshold of the committed law with rent constant k"""
    V0_ = S / (2 * a)
    V1 = (2 * k * V0_ ** 2) ** (1 / 3)
    return V1, C0 * (1 - V1 / V0_) ** 1.5


# ----------------------------------------------------------------------------
# A. best response with capacity on demand, frozen linear rule
def best_response(eta, lam, D, kap):
    E = lambda L: math.exp(eta * L * L / D) * integrate.quad(lambda s: math.exp(-eta * s * s / D), 0, L)[0]
    psi = lambda L: (L - kap) * D - (D - 2 * eta * L * (L - kap)) * E(L)
    L1 = (kap + math.sqrt(kap ** 2 + 2 * D / eta)) / 2
    Ls = optimize.brentq(psi, kap, L1, xtol=1e-14)
    Gam = (D - 2 * eta * Ls * (Ls - kap)) / (2 * lam)
    return Ls, Gam, E, psi, L1


def section_A():
    print("A. Best response with capacity on demand (frozen linear price rule)")
    cases = []
    # Law IV equilibrium profiles: N = 1 (a = 1/4), N = 3 (a = 1/4), N = 2 (a = 0)
    for (N, a) in ((1, 0.25), (3, 0.25), (2, 0.0)):
        q = lambda V: (S - 2 * a * V) / V
        g = lambda V: math.sqrt(V / (2 * K)) - 1 - q(V) / (2 * (N * a + (N - 1) * q(V)))
        Vhi = S / (2 * a) * (1 - 1e-12) if a > 0 else 50.0
        VN = optimize.brentq(g, 2 * K * (1 + 1e-12), Vhi)
        c = SZ * math.sqrt(S - 2 * a * VN)
        lam = c / SZ ** 2
        b = c / (N * VN)
        eta = a + lam * (N - 1) * b
        D = S + lam ** 2 * SZ ** 2
        cases.append((N, a, VN, lam, b, eta, D))
    for (N, a, VN, lam, b, eta, D) in cases:
        print(f"  -- N={N}, a={a}: V_N={VN:.6f} lambda={lam:.6f} eta={eta:.6f} D={D:.6f}")
        Ls, Gam, E, psi, L1 = best_response(eta, lam, D, KAP)
        committed = b * (VN - math.sqrt(2 * K * VN))
        reactive = b * (VN - math.sqrt(2 / math.pi) * math.sqrt(2 * K * VN))
        U = lambda z: D / (2 * (eta + lam * z))
        blr = -optimize.minimize_scalar(lambda z: -(z * (U(z) - KAP * math.sqrt(2 * U(z) / math.pi))),
                                        bounds=(1e-9, 50), method="bounded").fun
        print(f"     L*={Ls:.8f}  Gamma_ad={Gam:.8f}  committed={committed:.8f}  "
              f"reactive linear={reactive:.8f}  best linear on demand={blr:.8f}  D/(2 lambda)={D/(2*lam):.8f}")
        check("A1 root L* lies in (kappa, L1) and psi is increasing",
              KAP < Ls < L1 and all(psi(x) < psi(y) for x, y in zip(np.linspace(KAP, L1, 200)[:-1], np.linspace(KAP, L1, 200)[1:])))
        check("A2 ordering committed < reactive linear <= best linear on demand < Gamma_ad < D/(2 lambda)",
              committed < reactive <= blr + 1e-12 < Gam < D / (2 * lam))
        # verification inequalities on a grid
        wp = lambda e: (2 * Gam / D) * E(e) if abs(e) <= Ls else None
        es = np.linspace(0, Ls, 2001)
        wps = np.array([(2 * Gam / D) * E(e) for e in es])
        u = es - lam * wps
        check("A3 inside the band 0 <= e - lambda w'(e) <= kappa, increasing; value matching and smooth fit at L*",
              np.all(np.diff(u) >= -1e-12) and abs(u[-1] - KAP) < 1e-9 and u[0] == 0
              and abs((2 * Gam / D) + (2 * eta * Ls / D) * wps[-1] - 1 / lam) < 1e-9,
              f"max u={u.max():.10f} kappa={KAP:.10f}")
        eo = np.linspace(Ls, Ls + 30, 3001)
        lhs = D / (2 * lam) - eta * eo * (eo - KAP) / lam
        check("A4 outside the band (D/2)w'' - eta e w' <= Gamma_ad", np.all(lhs <= Gam + 1e-12))
        # independent maximisation over reflecting barriers
        def refl(L):
            Z = 2 * integrate.quad(lambda e: math.exp(-eta * e * e / D), 0, L)[0]
            return D * math.exp(-eta * L * L / D) / Z * (L - KAP) / lam
        r = optimize.minimize_scalar(lambda L: -refl(L), bounds=(KAP, 20), method="bounded", options={"xatol": 1e-12})
        check("A5 maximising the reflected payoff over the barrier gives (L*, Gamma_ad)",
              abs(r.x - Ls) < 1e-5 and abs(-r.fun - Gam) < 1e-10, f"argmax={r.x:.8f} max={-r.fun:.10f}")
        # penalised policies x = M sign(e)(|e|-L*)_+
        def pay(M):
            w = lambda e: math.exp(-(eta * e * e + lam * M * max(abs(e) - Ls, 0) ** 2) / D)
            hi = Ls + 30 / math.sqrt(M)
            Z = 2 * integrate.quad(w, 0, Ls)[0] + 2 * integrate.quad(w, Ls, hi)[0]
            return 2 * integrate.quad(lambda e: M * (e - Ls) * (e - KAP) * w(e), Ls, hi)[0] / Z
        ps = [pay(M) for M in (1, 10, 100, 1e3, 1e4, 1e5, 1e6)]
        check("A6 penalised policies increase to Gamma_ad and stay below it",
              all(x < y for x, y in zip(ps[:-1], ps[1:])) and ps[-1] < Gam and Gam - ps[-1] < 1e-4 * Gam,
              "payoffs " + " ".join(f"{x:.6f}" for x in ps))
    # Monte Carlo of a penalised policy against the frozen rule (N = 1 benchmark)
    N, a, VN, lam, b, eta, D = cases[0]
    Ls, Gam, *_ = best_response(eta, lam, D, KAP)
    M = 50.0
    rng = np.random.default_rng(11)
    npath, dt, T = 4000, 5e-4, 60.0
    e = rng.normal(0, 0.7, npath)
    acc = 0.0
    cnt = 0
    nst = int(T / dt)
    for it in range(nst):
        x = M * np.sign(e) * np.maximum(np.abs(e) - Ls, 0)
        if it > nst // 6:
            acc += np.mean(x * e - KAP * np.abs(x)); cnt += 1
        e = e - (eta * e + lam * x) * dt + math.sqrt(D * dt) * rng.standard_normal(npath)
    mc = acc / cnt
    w = lambda e_: math.exp(-(eta * e_ * e_ + lam * M * max(abs(e_) - Ls, 0) ** 2) / D)
    Z = 2 * integrate.quad(w, 0, Ls)[0] + 2 * integrate.quad(w, Ls, Ls + 6)[0]
    ex = 2 * integrate.quad(lambda e_: M * (e_ - Ls) * (e_ - KAP) * w(e_), Ls, Ls + 6)[0] / Z
    check("A7 [num] Monte Carlo payoff of the penalised policy (M=50) matches the stationary quadrature within 0.01",
          abs(mc - ex) < 0.01, f"MC={mc:.4f} quadrature={ex:.4f} Gamma_ad={Gam:.4f}")


# ----------------------------------------------------------------------------
# B. score profiles, a = 0
def soft_density(L, M, c0=C0):
    Z = 2 * L + math.sqrt(2 * math.pi * c0 / M)
    rho = lambda e: np.exp(-M * np.maximum(np.abs(e) - L, 0) ** 2 / (2 * c0)) / Z
    V = 2 * integrate.quad(lambda e: e * e * float(rho(e)), 0, L)[0] + \
        2 * integrate.quad(lambda e: e * e * float(rho(e)), L, L + 40 * math.sqrt(c0 / M))[0]
    return rho, Z, V


def jobB(args):
    kind, L, M, seed, dt, T, dx = args
    rho, Z, V = soft_density(L, M)
    if kind == "stationary":
        r = run_filter(phi_soft(L, M), 0.0, S, SZ, KAP, T, dt, seed, G=6.0, dx=dx,
                       prior_density=rho, record_shape=True)
    else:  # re-entry from a Gaussian prior of the same variance
        r = run_filter(phi_soft(L, M), 0.0, S, SZ, KAP, 40.02, dt, seed, G=6.0, dx=dx,
                       prior_sd=math.sqrt(V), burn=0.0, shape_times=[0, 1, 2, 5, 10, 20, 40])
    return kind, L, M, seed, dt, T, dx, r


def section_B(quick):
    print("B. Score profiles under exact Bayesian pricing, a = 0")
    # B1 variational inequality sqrt(3V) * TV >= 1
    rng = np.random.default_rng(5)
    x = np.linspace(-40, 40, 400001)
    dx = x[1] - x[0]
    worst = 9.0
    for _ in range(300):
        m = rng.integers(1, 5)
        mus = rng.normal(0, 2, m); sds = rng.uniform(0.2, 3, m); w = rng.dirichlet(np.ones(m))
        rho = sum(wi * np.exp(-(x - mi) ** 2 / (2 * si * si)) / (si * math.sqrt(2 * math.pi)) for wi, mi, si in zip(w, mus, sds))
        mean = np.sum(x * rho) * dx
        V = np.sum((x - mean) ** 2 * rho) * dx
        tv = np.sum(np.abs(np.diff(rho)))
        worst = min(worst, math.sqrt(3 * V) * tv)
    check("B1 sqrt(3V)*int|rho'| >= 1 on 300 random Gaussian mixtures", worst >= 1, f"min={worst:.4f}")
    ratios = []
    for n in (2, 4, 8, 16, 64, 256):
        tv = 1 / special.gamma(1 + 1 / n)
        V = special.gamma(3 / n) / special.gamma(1 / n)
        ratios.append(math.sqrt(3 * V) * tv)
    check("B2 family exp(-|e|^n): ratio decreases to 1 (n=2 gives sqrt(6/pi))",
          all(a_ > b_ > 1 for a_, b_ in zip(ratios[:-1], ratios[1:])) and abs(ratios[0] - math.sqrt(6 / math.pi)) < 1e-12
          and ratios[-1] - 1 < 1e-3, " ".join(f"{r:.6f}" for r in ratios))
    # B3 constants
    floors = (2 * K, 4 * K / math.pi, 2 * K / 3)
    Vt = 9 * (2 * K / 3) / 4
    check("B3 static floors 2k > 4k/pi > 2k/3; tangent ray of c0(1-sqrt(2k/(3V))) touches at V=3k/2 with profit c0/3",
          floors[0] > floors[1] > floors[2] and abs(C0 * (1 - math.sqrt(2 * K / (3 * Vt))) - C0 / 3) < 1e-12
          and abs(Vt - 1.5 * K) < 1e-12
          and abs(optimize.minimize_scalar(lambda V: -(1 - math.sqrt(2 * K / (3 * V))) / V, bounds=(0.05, 5), method="bounded",
                                           options={"xatol": 1e-12}).x - Vt) < 1e-6,
          f"ray constants: 27k/pi={27*K/math.pi:.4f} (linear rule) vs 9k/2={4.5*K:.4f} (score rule), per unit F/c0")
    # B4 output theorem by Monte Carlo: Q is Brownian and independent of e_T
    L, M = 1.0, 8.0
    rho, Z, V = soft_density(L, M)
    npath, dt, T = 40000, 2e-3, 4.0
    g = np.linspace(-6, 6, 24001)
    cdf = np.cumsum(rho(g)); cdf /= cdf[-1]
    e = np.interp(rng.random(npath), cdf, g)
    lam = math.sqrt(S) / SZ
    nst = int(T / dt)
    Q = np.zeros(npath)
    snaps = {}
    for it in range(nst):
        xr = M * np.sign(e) * np.maximum(np.abs(e) - L, 0)
        dB = math.sqrt(dt) * rng.standard_normal(npath)
        dW = math.sqrt(dt) * rng.standard_normal(npath)
        dQ = xr * dt + SZ * dB
        Q += dQ
        e = e - lam * dQ + math.sqrt(S) * dW
        for s_ in (0.2, 1.0, 2.0):
            if it == nst - int(s_ / dt) - 1:
                snaps[s_] = Q.copy()
    se = 1 / math.sqrt(npath)
    cors = []
    for s_ in (0.2, 1.0, 2.0):
        inc = Q - snaps[s_]
        for f in (e, e ** 3, np.abs(e)):
            for h in (inc, inc ** 2):
                cors.append(np.corrcoef(f, h)[0, 1])
    cors += [np.corrcoef(e, Q)[0, 1], np.corrcoef(np.abs(e), Q ** 2)[0, 1]]
    varQ = np.var(Q) / (SZ ** 2 * T)
    kurt = np.mean(Q ** 4) / np.mean(Q ** 2) ** 2
    Vmc = np.mean(e * e)
    check("B4 [num] output theorem: 20 correlations between functions of e_T and of past order flow within 4 s.e.; "
          "Var Q_T/(sz^2 T) and kurtosis of Q_T Brownian; Var e_T equals the design variance",
          max(abs(c_) for c_ in cors) < 4 * se and abs(varQ - 1) < 0.03 and abs(kurt - 3) < 0.1 and abs(Vmc - V) < 0.02,
          f"max|corr|={max(abs(c_) for c_ in cors):.4f} (s.e. {se:.4f}) VarQ/T={varQ:.4f} kurt={kurt:.3f} V={Vmc:.4f} vs {V:.4f}")
    if quick:
        return
    # B5 / B6 grid filter
    jobs = [("stationary", 1.0, 8.0, 1, 1e-3, 400, 0.02), ("stationary", 1.0, 8.0, 2, 1e-3, 400, 0.02),
            ("stationary", 1.0, 8.0, 1, 2.5e-4, 200, 0.01), ("stationary", 1.0, 8.0, 2, 2.5e-4, 200, 0.01),
            ("stationary", 1.2, 100.0, 7, 2.5e-4, 200, 0.02),
            ("reentry", 1.0, 8.0, 3, 1e-3, 0, 0.02), ("reentry", 1.0, 8.0, 4, 1e-3, 0, 0.02)]
    with Pool(WORKERS) as p:
        res = p.map(jobB, jobs)
    eg = np.linspace(-4, 4, 401)
    target = rho(eg)
    Pi_exact = C0 * (1 - 2 * KAP / Z)
    meanTV = {}
    for kind, L, M, seed, dt, T, dx_, r in res:
        if kind == "stationary":
            rho_, Z_, V_ = soft_density(L, M)
            dists = 0.5 * np.sum(np.abs(r["shapes"] - rho_(eg)), axis=1) * (eg[1] - eg[0])
            ex = C0 * (1 - 2 * KAP / Z_)
            if M != 8.0:
                print(f"  [info] sharp barrier (L={L}, M={M}, dt={dt}) at a=0: the grid filter is NOT accurate here: "
                      f"Pi={r['Pi_rb']:.4f} against the exact {ex:.4f}, V={r['V_rb']:.4f} against {V_:.4f}, "
                      f"max TV distance {dists.max():.3f}. Barriers this sharp are outside the validated range "
                      "and are not used for a > 0.", flush=True)
                continue
            meanTV.setdefault(dt, []).append(dists.mean())
            check(f"B5 [num] a=0 score profile under the grid filter (L={L}, M={M}, dt={dt}): E c = c0 and E c^2 = c0^2 within 0.01, "
                  "profit within 0.005 and variance within 0.01 of the closed forms",
                  abs(r["c"] - C0) < 0.01 and abs(r["c2"] - C0 ** 2) < 0.01
                  and abs(r["Pi_rb"] - ex) < 0.005 and abs(r["V_rb"] - V_) < 0.01,
                  f"seed {seed}: TV distance of posterior shape to rho: mean {dists.mean():.4f} max {dists.max():.4f}; E c={r['c']:.4f} "
                  f"E c^2={r['c2']:.4f} Pi={r['Pi_rb']:.4f} (exact {ex:.4f}, path estimate {r['Pi_raw']:.3f}) V={r['V_rb']:.4f} (exact {V_:.4f})")
    for kind, L, M, seed, dt, T, dx_, r in res:
        if kind == "reentry":
            d = 0.5 * np.sum(np.abs(r["shapes"] - target), axis=1) * (eg[1] - eg[0])
            check("B6 [num] re-entry: from a Gaussian prior the posterior returns to the score shape (TV distance at t=40 below 0.05 and below a third of its initial value)",
                  d[-1] < 0.05 and d[-1] < d[0] / 3,
                  f"seed {seed}: TV distance at t=0,1,2,5,10,20,40: " + " ".join(f"{x:.3f}" for x in d))
    co, fi = np.mean(meanTV[1e-3]), np.mean(meanTV[2.5e-4])
    check("B7 [num] the deviation of the filtered shape from rho is a discretisation effect: its mean falls when dt and dx are refined, and is below 0.02",
          fi < co and fi < 0.02, f"mean TV distance {co:.4f} at dt=1e-3, dx=0.02; {fi:.4f} at dt=2.5e-4, dx=0.01")


# ----------------------------------------------------------------------------
# C. a > 0
def jobC(args):
    tag, L, M, seed, dt, T = args
    if tag == "lin":
        r = run_filter(phi_lin(L), A, S, SZ, KAP, T, dt, seed, prior_sd=0.9)
    else:
        r = run_filter(phi_soft(L, M), A, S, SZ, KAP, T, dt, seed, prior_sd=0.8)
    r.pop("shapes", None)
    return tag, L, M, seed, dt, r


def section_C(quick):
    print("C. Mean-reverting fundamental, a = 1/4")
    V1c, Fc = fold(K)
    V1s, Fs = fold(2 * K / math.pi)
    V1t, Ft = fold(K / 3)
    print(f"  committed: V1={V1c:.6f} F_c={Fc:.6f};  linear on demand (k -> 2k/pi): V1={V1s:.6f} F={Fs:.6f};"
          f"  k -> k/3: V1={V1t:.6f} F={Ft:.6f}")
    for k_ in (K, 2 * K / math.pi, K / 3):
        V1, F = fold(k_)
        r = optimize.minimize_scalar(lambda V: -Phi(V, k_), bounds=(2 * k_, V0 - 1e-9), method="bounded", options={"xatol": 1e-13})
        check(f"C1 cubic V1^3 = 2k'V0^2 and F = c0(1-V1/V0)^(3/2) at k'={k_:.5f}", abs(r.x - V1) < 1e-6 and abs(-r.fun - F) < 1e-12)
    check("C2 universal collapse bound: jump >= V0 (F/c0)^2 is implied by, and weaker than, the committed jump V0 - V1",
          V0 * (Fc / C0) ** 2 <= V0 - V1c and abs(V0 * (Fc / C0) ** 2 - V0 * (1 - V1c / V0) ** 3) < 1e-12,
          f"V0(Fc/c0)^2={V0*(Fc/C0)**2:.4f} <= V0-V1={V0-V1c:.4f};  with F=F_sc: {V0*(Fs/C0)**2:.4f}")
    # C3 Gaussianisation in the deterministic-shape class
    x = np.linspace(-30, 30, 120001)
    dx = x[1] - x[0]
    rho0 = (np.abs(x) < 1.5) / 3.0
    k3 = [np.sum(x ** j * rho0) * dx for j in (2, 4)]
    out = []
    for t in (0.0, 0.5, 1, 2, 4, 8):
        # hold the variance at v = 0.75: e_t = e^{-at} e_0 + N(0, s_t), s_t = v (1 - e^{-2at})
        sc = math.exp(-A * t); v = 0.75
        st = v * (1 - sc ** 2)
        base = (np.abs(x) < 1.5 * sc) / (3.0 * sc)
        if st > 0:
            ker = np.exp(-x ** 2 / (2 * st)); ker /= ker.sum()
            rho = np.convolve(base, ker, mode="same")
        else:
            rho = base
        vv = np.sum(x * x * rho) * dx
        out.append(math.sqrt(vv) * np.sum(np.abs(np.diff(rho))))
    check("C3 deterministic-shape class, a>0: sqrt(v)*int|rho_t'| rises from 1/sqrt3 to sqrt(2/pi)",
          abs(out[0] - 1 / math.sqrt(3)) < 1e-3 and all(a_ <= b_ + 1e-9 for a_, b_ in zip(out[:-1], out[1:]))
          and abs(out[-1] - math.sqrt(2 / math.pi)) < 2e-3,
          " ".join(f"{o:.4f}" for o in out) + f"  (1/sqrt3={1/math.sqrt(3):.4f}, sqrt(2/pi)={math.sqrt(2/math.pi):.4f})")
    if quick:
        return
    beta = cfun(V1s) / V1s
    jobs = [("lin", beta, 0.0, 1, 1e-3, 400.0)]
    scanL = (0.2, 0.5, 0.7, 0.9, 1.1, 1.3, 1.6, 2.0, 2.4)
    jobs += [("soft", L, 20.0, 21, 1e-3, 500.0) for L in scanL]
    jobs += [("soft", 1.1, 20.0, s_, 1e-3, 800.0) for s_ in (1, 2, 3, 4)]
    jobs += [("soft", 1.1, 20.0, s_, 5e-4, 400.0) for s_ in (5, 6)]
    jobs += [("soft", 1.1, 20.0, s_, 2.5e-4, 300.0) for s_ in (7, 8)]
    with Pool(WORKERS) as p:
        res = p.map(jobC, jobs)
    lin = res[0][5]
    check("C4 [num] filter reproduces the linear Gaussian profile: V=V1, profit=F_sc within 0.005",
          abs(lin["V_rb"] - V1s) < 0.005 and abs(lin["Pi_rb"] - Fs) < 0.005,
          f"V={lin['V_rb']:.4f} (V1={V1s:.4f}) Pi={lin['Pi_rb']:.4f} (F_sc={Fs:.4f})")
    ok_id, ok_env, ok_jump = True, True, True
    gaps = []
    print("     tag     L      M   seed    dt      Pi_rb   Pi_path    V      Ec^2/sz^2  Sigma-2aV   c(V)")
    for tag, L, M, seed, dt, r in res:
        print(f"     {tag:5s} {L:6.3f} {M:6.1f} {seed:4d} {dt:8.5f} {r['Pi_rb']:8.4f} {r['Pi_raw']:8.4f} {r['V_rb']:7.4f}"
              f"  {r['innov_lhs']:8.4f}  {r['innov_rhs']:8.4f}  {cfun(r['V_rb']):7.4f}")
        ok_id &= abs(r["innov_gap"]) < 4 * r["innov_gap_se"] + 0.012
        gaps.append((r["innov_gap"], r["innov_gap_se"]))
        ok_env &= r["Pi_rb"] <= r["c"] <= math.sqrt(r["c2"]) + 1e-9 and r["Pi_rb"] <= cfun(r["V_rb"])
        if r["Pi_rb"] > 0:
            ok_jump &= r["V_rb"] <= V0 * (1 - (r["Pi_rb"] / C0) ** 2)
    check("C5 [num] innovations identity: time average of Sigma - 2a v_t - c_t^2/sz^2 is zero within 4 batch-mean s.e. + 0.012 in every filter run "
          "(0.012 = allowance for discretisation bias, about 1% of Sigma)",
          ok_id, "gap (s.e.): " + " ".join(f"{g:+.4f}({s_:.4f})" for g, s_ in gaps))
    check("C6 [num] universal envelope in every run: Pi <= E c <= (E c^2)^(1/2), Pi <= c(V) and V <= V0(1-(Pi/c0)^2)", ok_env and ok_jump)
    scan = [(L, r["Pi_rb"], r["V_rb"]) for tag, L, M, seed, dt, r in res if tag == "soft" and seed == 21]
    pis = [s_[1] for s_ in scan]
    imax = int(np.argmax(pis))
    check("C7 [num] threshold profiles (M=20): surplus is single-peaked in the barrier with an interior maximum, "
          "and the variance increases with the barrier",
          0 < imax < len(pis) - 1 and all(x < y for x, y in zip(pis[:imax], pis[1:imax + 1]))
          and all(x > y for x, y in zip(pis[imax:-1], pis[imax + 1:]))
          and all(x[2] < y[2] for x, y in zip(scan[:-1], scan[1:])),
          "L:Pi/V  " + " ".join(f"{L:.1f}:{p_:.3f}/{v_:.3f}" for L, p_, v_ in scan))
    runs = [(dt, seed, r["Pi_rb"], r["Pi_se"], r["V_rb"]) for tag, L, M, seed, dt, r in res
            if tag == "soft" and L == 1.1 and seed != 21]
    allpi = np.array([x[2] for x in runs])
    print("     L=1.1, M=20 by step: " + "  ".join(f"dt={dt:g} seed {seed}: {p_:.4f} (batch s.e. {se_:.4f})" for dt, seed, p_, se_, _ in runs))
    check("C8 [num] threshold profile (L=1.1, M=20): all eight runs at three step sizes lie within 0.012 of each other "
          "and each exceeds the linear on-demand threshold F_sc by more than 0.08",
          allpi.max() - allpi.min() < 0.012 and allpi.min() > Fs + 0.08,
          f"Pi in [{allpi.min():.4f}, {allpi.max():.4f}], mean {allpi.mean():.4f}, V about {np.mean([x[4] for x in runs]):.3f};  "
          f"F_c={Fc:.4f} F_sc={Fs:.4f} F(k/3)={Ft:.4f} c0={C0:.4f}")


if __name__ == "__main__":
    quick = "--quick" in sys.argv
    section_A()
    section_B(quick)
    section_C(quick)
    print()
    if FAILS:
        print(f"{len(FAILS)} check(s) FAILED:")
        for f in FAILS:
            print("   ", f)
        sys.exit(1)
    print("ALL CHECKS PASSED" + (" (quick mode: filter runs skipped)" if quick else ""))
