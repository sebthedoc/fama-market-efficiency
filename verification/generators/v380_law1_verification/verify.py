"""Numerical checks for law1_hjb_logn.tex. Run: python3 verify.py  (at most 4 processes)."""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import os
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[v] = "1"
import sys
from multiprocessing import Pool
import numpy as np
import mpmath as mp
from scipy.integrate import solve_ivp
from scipy.optimize import minimize

FAIL = []


def check(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + ("  " + detail if detail else ""), flush=True)
    if not ok:
        FAIL.append(name)


# ---------------------------------------------------------------- model
class Model:
    def __init__(self, gam, rho, kap, sig, mbar, T):
        self.g, self.rho, self.kap, self.sig, self.mbar, self.T = gam, rho, kap, sig, mbar, T
        self.a, self.b = (1 - gam) / gam, rho * sig
        self.c = sig * np.sqrt(1 - rho**2)
        a, b = self.a, self.b

        def rhs(th, z):
            C, B, A = z
            # informed HJB in time to go theta
            dC = a * (1 + b * C) ** 2 - 2 * kap * C + sig**2 * C**2
            dB = a * (1 + b * C) * b * B + kap * mbar * C - kap * B + sig**2 * B * C
            dA = a / 2 * b**2 * B**2 + kap * mbar * B + sig**2 / 2 * (C + B**2)
            return [dC, dB, dA]

        def blow(th, z):
            return abs(z[0]) - 50.0
        blow.terminal = True
        s = solve_ivp(rhs, (0, T), [0, 0, 0], rtol=1e-12, atol=1e-14, dense_output=True, events=blow)
        self.ok = s.status == 0
        self.sol, self.rhs = s.sol, rhs

    def CBA(self, t):
        return self.sol(self.T - t)

    def du(self, u):
        return self.sig**2 - 2 * self.kap * u - (self.b + u) ** 2


def segments(sched, T):
    """sched: sorted disjoint closed intervals of access -> list of (start, end, access)."""
    out, t = [], 0.0
    for s, e in sched:
        if s > t:
            out.append((t, s, False))
        out.append((s, e, True))
        t = e
    if T > t:
        out.append((t, T, False))
    return out


def variance_paths(M, sched, u0, n=4001):
    paths = []
    for (s, e, acc) in segments(sched, M.T):
        ts = np.linspace(s, e, n)
        if acc:
            us = np.zeros_like(ts)
        else:
            start = u0 if s == 0 else 0.0
            us = solve_ivp(lambda t, u: [M.du(u[0])], (s, e), [start], t_eval=ts, rtol=1e-12, atol=1e-14).y[0]
        paths.append((s, e, acc, ts, us))
    return paths


def random_model(rng, gam=None):
    while True:
        g = gam if gam is not None else (rng.uniform(0.3, 0.95) if rng.random() < 0.5 else rng.uniform(1.1, 10))
        M = Model(g, rng.uniform(-1, 1), rng.uniform(0.05, 1.5), rng.uniform(0.05, 0.8), rng.uniform(-0.5, 0.5),
                  rng.uniform(0.3, 6))
        if M.ok:
            return M


def positivity_task(seed):
    rng = np.random.default_rng(seed)
    worst_id, min_ratio, n = 0.0, np.inf, 0
    while n < 150:
        M = random_model(rng, gam=rng.uniform(0.2, 0.98))
        C0 = M.CBA(0)[0]
        if C0 <= 0:
            continue
        u0 = rng.uniform(0, 0.999) / C0
        ts = np.linspace(0, M.T, 400)
        us = solve_ivp(lambda t, u: [M.du(u[0])], (0, M.T), [u0], t_eval=ts, rtol=1e-12, atol=1e-14).y[0]
        C = np.array([M.CBA(t)[0] for t in ts])
        D = 1 - us * C
        dC = M.a * (1 + M.b * C) ** 2 - 2 * M.kap * C + M.sig**2 * C**2
        lhs = -M.du(us) * C + us * dC
        rhs = -M.sig**2 * C * D + C * (M.b + us) ** 2 + M.a * us * (1 + M.b * C) ** 2
        worst_id = max(worst_id, np.max(np.abs(lhs - rhs) / (1 + np.abs(lhs))))
        # lower bound D(t) >= D(0) exp(-sig^2 int C)
        I = np.concatenate([[0], np.cumsum((C[1:] + C[:-1]) / 2 * np.diff(ts))])
        min_ratio = min(min_ratio, np.min(D / (D[0] * np.exp(-M.sig**2 * I))))
        n += 1
    return worst_id, min_ratio


def hjb_task(seed):
    """Residual of the uninformed equation for Phi = G_u[f^I] - (1-gamma) Lambda, coefficient by coefficient."""
    rng = np.random.default_rng(seed)
    worst, n = 0.0, 0
    while n < 300:
        M = random_model(rng)
        t = rng.uniform(0, M.T)
        C, B, A = M.CBA(t)
        u = rng.uniform(0, 1.0) * (min(0.9 / C, 1.0) if C > 0 else 1.0)
        if n % 10 == 0:
            u = 0.0
        D = 1 - u * C
        dC, dB, dA = [-v for v in M.rhs(M.T - t, [C, B, A])]  # calendar derivatives
        du = M.du(u)
        Cu, Bu = C / D, B / D
        dD = -du * C - u * dC
        dCu = dC / D - C * dD / D**2
        dBu = dB / D - B * dD / D**2
        dAu = dA - dD / (2 * D) + du * B**2 / (2 * D) + u * B * dB / D - u * B**2 * dD / (2 * D**2)
        g = (1 + M.b * C) ** 2 * u / (2 * M.g * D)
        dAu += (1 - M.g) * g  # -(1-gamma) dLambda/dt
        s = M.b + u
        k, mb, a = M.kap, M.mbar, M.a
        r2 = dCu / 2 + a / 2 * (1 + s * Cu) ** 2 - k * Cu + s**2 / 2 * Cu**2
        r1 = dBu + a * (1 + s * Cu) * s * Bu + k * mb * Cu - k * Bu + s**2 * Cu * Bu
        r0 = dAu + a / 2 * s**2 * Bu**2 + k * mb * Bu + s**2 / 2 * (Cu + Bu**2)
        scale = 1 + abs(dCu) + abs(dBu) + abs(dAu)
        worst = max(worst, max(abs(r2), abs(r1), abs(r0)) / scale)
        n += 1
    return worst


def mc_task(args):
    """Monte Carlo of the schedule problem: E U(W*), E[zeta W*], dual moment, and perturbed strategies."""
    seed, gam, rho, sched, u0, paths_n = args
    M = Model(gam, rho, 0.6, 0.3, 0.2, 2.0)
    m0hat = 0.25
    vp = variance_paths(M, sched, u0, n=20001)
    # Lambda(0)
    Lam0 = 0.0
    for s, e, acc, ts, us in vp:
        if not acc:
            C = np.array([M.CBA(t)[0] for t in ts])
            Lam0 += np.trapezoid((1 + M.b * C) ** 2 * us / (2 * gam * (1 - us * C)), ts)
    C, B, A = M.CBA(0.0)
    D = 1 - u0 * C
    f0 = A - 0.5 * np.log(D) + u0 * B**2 / (2 * D) + B / D * m0hat + C / D * m0hat**2 / 2 - (1 - gam) * Lam0
    rng = np.random.default_rng(seed)
    dt = 1 / 800
    pert = [(1.0, 0.0), (0.8, 0.0), (1.2, 0.0), (1.0, 0.15), (1.0, -0.15)]
    N = paths_n
    logW = np.zeros((len(pert), N))
    logz = np.zeros(N)
    m = m0hat + np.sqrt(u0) * rng.standard_normal(N)  # hidden truth
    y = np.full(N, m0hat)

    def coefs(t, u, acc):
        C, B, _ = M.CBA(t)
        if acc:
            return C, B
        return C / (1 - u * C), B / (1 - u * C)

    def f_at(t, u, z):
        C, B, A = M.CBA(t)
        D = 1 - u * C
        return A - 0.5 * np.log(D) + u * B**2 / (2 * D) + B / D * z + C / D * z**2 / 2

    ulast = u0
    for s, e, acc, ts, us in vp:
        if acc:  # entry jump
            logz += f_at(s, 0.0, m) - f_at(s, ulast, y)
            y = m.copy()
        n = max(1, int(round((e - s) / dt)))
        h = (e - s) / n
        for i in range(n):
            t = s + i * h
            u = 0.0 if acc else float(np.interp(t, ts, us))
            tm = t + h / 2
            um = 0.0 if acc else float(np.interp(tm, ts, us))
            Cc, Bc = coefs(t, u, acc)
            bs = M.b if acc else M.b + u
            cs = M.c if acc else 0.0
            fy = Bc + Cc * y
            pi = (y + bs * fy) / gam
            x1, x2 = rng.standard_normal((2, N))
            dB = np.sqrt(h) * x1
            dZperp = np.sqrt(h) * x2
            dm = M.kap * (M.mbar - m) * h + M.sig * (M.rho * dB + np.sqrt(1 - M.rho**2) * dZperp)
            dR = m * h + dB
            dbeta = dR - y * h
            for j, (mult, shift) in enumerate(pert):
                p = mult * pi + shift
                logW[j] += p * dR - p**2 * h / 2
            th1, th2 = -y, cs * fy
            logz += th1 * dbeta + th2 * dZperp - (th1**2 + th2**2) * h / 2
            m = m + dm
            if acc:
                y = m.copy()
            else:
                y = y + M.kap * (M.mbar - y) * h + (M.b + um) * dbeta
        ulast = 0.0 if acc else us[-1]

    def mean_se(x):
        return x.mean(), x.std() / np.sqrt(len(x))

    value = np.exp(f0) / (1 - gam)
    U = [mean_se(np.exp((1 - gam) * lw) / (1 - gam)) for lw in logW]
    zW = [mean_se(np.exp(logz + lw)) for lw in logW]
    dual = mean_se(np.exp(logz * (1 - 1 / gam)))
    return args, value, U, zW, dual, np.exp(f0 / gam)


# ---------------------------------------------------------------- K(q)
def L(x):
    return -(1 - x) * np.log1p(-x) / x


def ratio(P, q):
    l = P / q
    chi = np.sum(q * (l - 1) ** 2)
    nz = l > 0
    return np.sum(q[nz] * l[nz] * np.log(l[nz])) / chi if chi > 1e-12 else 0.5


def K_task(seed):
    rng = np.random.default_rng(seed)
    worst = -np.inf
    cases = 0
    for n in range(3, 11):
        for alpha in (0.3, 1.0, 5.0, None):
            q = np.ones(n) / n if alpha is None else rng.dirichlet(np.ones(n) * alpha)
            q = np.clip(q, 1e-3, None)
            q = q / q.sum()
            m = q.min()
            F = lambda P: np.sum(q * (lambda l: np.where(l > 0, l * np.log(np.where(l > 0, l, 1.0)), 0.0)
                                      - L(m) * (l - 1) ** 2)(P / q))
            best = max(F(rng.dirichlet(np.ones(n) * a)) for a in (0.05, 0.3, 1.0) for _ in range(1500))
            # all conditionals
            for mask in range(1, 2**n - 1):
                idx = np.array([(mask >> i) & 1 for i in range(n)], bool)
                best = max(best, F(np.where(idx, q, 0) / q[idx].sum()))
            for _ in range(12):
                x0 = rng.dirichlet(np.ones(n) * 0.4)
                res = minimize(lambda x: -F(np.clip(x, 0, None) / np.clip(x, 0, None).sum()), x0,
                               method="SLSQP", bounds=[(0, 1)] * n,
                               constraints={"type": "eq", "fun": lambda x: x.sum() - 1}, options={"maxiter": 200})
                P = np.clip(res.x, 0, None)
                best = max(best, F(P / P.sum()))
            worst = max(worst, best)
            # attainment
            P = q.copy()
            P[np.argmin(q)] = 0
            P /= P.sum()
            assert abs(ratio(P, q) - L(m)) < 1e-9
            cases += 1
    return worst, cases


def family_task(seed):
    """The partial-support family of the proof: t >= 1/(1-m) whenever s<1 and q(N)>=m."""
    rng = np.random.default_rng(seed)
    bad = 0
    for _ in range(200000):
        m = rng.uniform(1e-4, 1 / 3)
        w = rng.uniform(m, 1 - 2 * m)
        z = rng.uniform(m, 1 - w)
        r = 1 - w - z
        if r <= 0:
            continue
        s = rng.uniform(0, 1)
        t = (1 - w * s) / r
        if t < 1 / (1 - m) * (1 - 1e-12):
            bad += 1
    return bad


def main():
    with Pool(4) as pool:
        res = pool.map(positivity_task, range(4))
        check("identity for dD/dt (600 paths)", max(r[0] for r in res) < 1e-8, f"max rel err {max(r[0] for r in res):.1e}")
        check("D(t) >= D(0) exp(-sig^2 int C)", min(r[1] for r in res) > 1 - 1e-7, f"min ratio {min(r[1] for r in res):.9f}")
        w = max(pool.map(hjb_task, range(10, 14)))
        check("uninformed HJB residual (1200 draws incl. u=0)", w < 1e-9, f"max {w:.1e}")

        jobs = [(1, 3.0, -0.7, [(0.5, 0.9), (1.4, 1.6)], 0.05, 200000),
                (2, 5.0, 0.4, [(0.0, 0.6), (1.2, 1.2)], 0.08, 200000),
                (3, 1.8, -1.0, [(0.3, 1.0), (1.5, 2.0)], 0.10, 200000),
                (4, 0.75, -0.5, [(0.4, 1.1)], 0.05, 200000)]
        for args, value, U, zW, dual, dual_th in pool.map(mc_task, jobs):
            tag = f"gamma={args[1]} rho={args[2]} sched={args[3]}"
            print(f"  {tag}: value {value:.6f}  E U(W*) {U[0][0]:.6f}+-{U[0][1]:.6f}  "
                  f"E zW* {zW[0][0]:.4f}+-{zW[0][1]:.4f}  dual {dual[0]:.5f}+-{dual[1]:.5f} theory {dual_th:.5f}")
            tol = lambda se, v: 4 * se + 2e-3 * abs(v)  # sampling error plus Euler bias
            check("MC value attained " + tag, abs(U[0][0] - value) < tol(U[0][1], value))
            check("MC E[zeta W*]=1 " + tag, abs(zW[0][0] - 1) < tol(zW[0][1], 1))
            check("MC dual moment " + tag, abs(dual[0] - dual_th) < tol(dual[1], dual_th))
            check("MC perturbed strategies below value " + tag,
                  all(u[0] <= value + tol(u[1], value) for u in U[1:]),
                  "gaps " + " ".join(f"{value - u[0]:.5f}" for u in U[1:]))
            check("MC E[zeta W]<=1 perturbed " + tag, all(z[0] <= 1 + tol(z[1], 1) for z in zW[1:]))

        res = pool.map(K_task, range(20, 24))
        worst = max(r[0] for r in res)
        check(f"max KL - L(q_min) chi2 <= 0, n=3..10 ({sum(r[1] for r in res)} priors)", worst < 1e-10, f"max {worst:.1e}")
        bad = sum(pool.map(family_task, range(30, 34)))
        check("partial-support family: t >= 1/(1-m)", bad == 0)

    mp.mp.dps = 50
    ok = True
    for i in range(1, 5001):
        d = mp.mpf(i) / 10000
        I = (mp.mpf("0.5") + d) * mp.log(1 + 2 * d) + ((mp.mpf("0.5") - d) * mp.log(1 - 2 * d) if i < 5000 else 0)
        gap = 2 * d * d - (1 - mp.exp(-I))
        ok &= (gap > 0) if i < 5000 else abs(gap) < mp.mpf("1e-45")
    check("binary: 1-exp(-I) <= 2 d^2 on 5000 points, equality at 1/2", ok)
    cs = [mp.mpf(1) / (2 * k * (2 * k - 1)) - mp.mpf(1) / (k * mp.mpf(2) ** k) for k in range(1, 200)]
    check("binary: coefficient signs", cs[0] == 0 and cs[1] < 0 and cs[2] < 0 and all(c > 0 for c in cs[3:]))
    print("FAILURES:", FAIL if FAIL else "none")
    sys.exit(1 if FAIL else 0)


if __name__ == "__main__":
    main()
