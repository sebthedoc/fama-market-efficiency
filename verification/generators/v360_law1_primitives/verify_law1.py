#!/usr/bin/env python3
"""Numerical verification of every identity and bound in law1_primitives.tex.

Single-threaded, deterministic (fixed seed). Run:  python3 verify_law1.py
Exit code 0 iff every check passes. Each check prints one line.
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
import sys
import numpy as np
from scipy.optimize import minimize_scalar, brentq, minimize
from scipy.special import logsumexp

rng = np.random.default_rng(20261223)
RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}  {detail}")


def rand_signal(n, d=1, scale=1.0):
    """Random finite signal: probabilities p (n,), increments delta (n,d), mean zero."""
    p = rng.dirichlet(np.ones(n))
    x = rng.normal(size=(n, d)) * scale
    x = x - p @ x
    return p, x


GH_X, GH_W = np.polynomial.hermite_e.hermegauss(120)
GH_W = GH_W / GH_W.sum()          # nodes/weights for N(0,1)

# ---------------------------------------------------------------------------
# Section 2. Quadratic class
# ---------------------------------------------------------------------------


def sec2_constrained():
    tau = 0.7
    worst_up, worst_lo, eq_un, eq_sh = -np.inf, -np.inf, 0.0, 0.0
    for trial in range(400):
        d = 2
        p, delta = rand_signal(6, d, scale=rng.uniform(0.1, 2))
        z0 = rng.normal(size=d)
        z = z0 + delta
        lo, hi = -rng.uniform(0.1, 1.5, d), rng.uniform(0.1, 1.5, d)

        def v(zz, lo=lo, hi=hi):
            th = np.clip(tau * zz, lo, hi)
            return th @ zz - th @ th / (2 * tau), th
        vs = np.array([v(zz)[0] for zz in z])
        ths = np.array([v(zz)[1] for zz in z])
        v0, th0 = v(z0)
        V = p @ vs - v0
        up = tau / 2 * p @ (delta ** 2).sum(1)
        low = p @ ((ths - th0) ** 2).sum(1) / (2 * tau)
        worst_up = max(worst_up, V - up)
        worst_lo = max(worst_lo, low - V)
        # unconstrained equality
        Vun = p @ (tau / 2 * (z ** 2).sum(1)) - tau / 2 * z0 @ z0
        eq_un = max(eq_un, abs(Vun - up))
        # constant shadow price: half-space theta_1 <= c binding in every state,
        # signal moves only coordinate 2
        c = -5.0
        d2 = delta.copy(); d2[:, 0] = 0.0
        z2 = z0 + d2

        def vh(zz):
            th = tau * zz.copy(); th[0] = min(th[0], c)
            return th @ zz - th @ th / (2 * tau)
        Vh = p @ np.array([vh(zz) for zz in z2]) - vh(z0)
        eq_sh = max(eq_sh, abs(Vh - tau / 2 * p @ (d2 ** 2).sum(1)))
    check("T2.1 constrained quadratic: V <= (tau/2)E|delta|^2", worst_up < 1e-12, f"max(V-bound)={worst_up:.2e}")
    check("T2.1 lower bound (1/2tau)E|theta_s-theta_0|^2 <= V", worst_lo < 1e-12, f"max(lower-V)={worst_lo:.2e}")
    check("T2.1 equality without constraints", eq_un < 1e-12, f"err={eq_un:.2e}")
    check("T2.1 equality with constant shadow price", eq_sh < 1e-12, f"err={eq_sh:.2e}")


def sec2_hetero():
    tau = 1.3
    err = 0.0
    for trial in range(200):
        p, delta = rand_signal(5); delta = delta[:, 0]
        z0 = rng.normal(); z = z0 + delta
        Vs = rng.uniform(0.3, 3, 5)
        # direct optimisation
        inf = p @ np.array([-minimize_scalar(lambda t, a=a, b=b: -(t * a - t * t * b / (2 * tau))).fun for a, b in zip(z, Vs)])
        un = -minimize_scalar(lambda t: -(t * z0 - t * t * (p @ Vs) / (2 * tau))).fun
        ident = tau / 2 * (p @ (delta ** 2 / Vs) + 2 * z0 * p @ (delta / Vs) + z0 ** 2 * (p @ (1 / Vs) - 1 / (p @ Vs)))
        err = max(err, abs(inf - un - ident))
    check("P2.2 heteroskedastic identity", err < 1e-8, f"err={err:.2e}")
    # failure with delta == 0
    p = np.array([0.5, 0.5]); Vs = np.array([0.5, 1.5]); z0 = 1.0
    gain = tau / 2 * z0 ** 2 * (p @ (1 / Vs) - 1 / (p @ Vs))
    check("P2.2 strict failure: Delta=0 but value>0", gain > 0.1, f"value={gain:.6f} (= tau/6 = {tau/6:.6f})")
    check("P2.2 example value equals tau z0^2/6", abs(gain - tau / 6) < 1e-14)


def sec2_quadutility():
    tau = 0.9
    worst, erri, gap0 = -np.inf, 0.0, np.inf
    for trial in range(300):
        p, delta = rand_signal(5, scale=rng.uniform(0.05, 2)); delta = delta[:, 0]
        z0 = rng.normal() * rng.choice([0, 1]); z = z0 + delta
        S = 1 + z ** 2; S0 = p @ S
        inf = p @ np.array([-minimize_scalar(lambda t, a=a, b=b: -(t * a - t * t * b / (2 * tau))).fun for a, b in zip(z, S)])
        un = -minimize_scalar(lambda t: -(t * z0 - t * t * S0 / (2 * tau))).fun
        G = inf - un
        closed = tau / 2 * (p @ (z ** 2 / S) - z0 ** 2 / S0)
        loss = tau / 2 * p @ (S * (z / S - z0 / S0) ** 2)
        erri = max(erri, abs(G - closed), abs(G - loss))
        bound = tau / 2 * (p @ delta ** 2) / (1 + z0 ** 2)
        worst = max(worst, G - bound)
        gap0 = min(gap0, (bound - G) / bound)
    check("P2.3 quadratic utility: closed form and loss form", erri < 1e-8, f"err={erri:.2e}")
    check("P2.3 G <= (tau/2)E delta^2/(1+z0^2), strictly", worst < 0 and gap0 > 0, f"max(G-bound)={worst:.2e}, min rel. slack={gap0:.3e}")
    # local coefficient (1-z0^2)^2/(1+z0^2)^3
    z0 = 0.6; eps = 1e-3
    p = np.array([.5, .5]); z = z0 + eps * np.array([1, -1.]); S = 1 + z ** 2; S0 = p @ S
    coef = (p @ (z ** 2 / S) - z0 ** 2 / S0) / eps ** 2
    check("P2.3 local coefficient (1-z0^2)^2/(1+z0^2)^3", abs(coef - (1 - z0 ** 2) ** 2 / (1 + z0 ** 2) ** 3) < 1e-5, f"num={coef:.6f}")

# ---------------------------------------------------------------------------
# Section 3. CARA with conditionally Gaussian payoff
# ---------------------------------------------------------------------------


def cara_direct(p, z, e, n, tau, v=0.0):
    """Certainty equivalents from the primitive: W=(theta+e_s)X+n_s+eta,
    X|s~N(z_s,1) integrated by Gauss-Hermite quadrature, eta~N(0,v)."""
    def logEU(theta_s):
        # theta_s: array over signals of positions
        pos = theta_s + e
        X = z[:, None] + GH_X[None, :]
        lg = logsumexp(-(pos[:, None] * X) / tau, b=GH_W[None, :], axis=1)
        return lg - n / tau + v / (2 * tau ** 2)
    # informed: per-signal optimum
    th_inf = np.array([minimize_scalar(lambda t, i=i: logsumexp(-((t + e[i]) * (z[i] + GH_X)) / tau, b=GH_W),
                                        bounds=(-60, 60), method="bounded", options={"xatol": 1e-12}).x for i in range(len(p))])
    CE_I = -tau * logsumexp(logEU(th_inf), b=p)
    res = minimize_scalar(lambda t: logsumexp(logEU(np.full(len(p), t)), b=p), bounds=(-60, 60), method="bounded", options={"xatol": 1e-12})
    CE_U = -tau * res.fun
    return CE_I - CE_U


def cara_identity(p, z, e, n, tau):
    a = tau * z - e
    lq = np.log(p) - n / tau - z ** 2 / 2
    lq -= logsumexp(lq)
    res = minimize_scalar(lambda t: logsumexp((t - a) ** 2 / (2 * tau ** 2) + lq), bounds=(-60, 60), method="bounded", options={"xatol": 1e-12})
    return tau * res.fun


def sec3():
    err = 0.0
    for trial in range(60):
        tau = rng.uniform(0.6, 2)
        k = 5
        p, delta = rand_signal(k, scale=rng.uniform(0.1, 1)); delta = delta[:, 0]
        z = rng.normal() * 0.7 + delta
        e = rng.normal(size=k) * 0.3 * tau * rng.choice([0, 1])
        n = rng.normal(size=k) * 0.3 * rng.choice([0, 1])
        d1 = cara_direct(p, z, e, n, tau, v=0.4)
        d2 = cara_identity(p, z, e, n, tau)
        err = max(err, abs(d1 - d2))
    check("T3.1 CARA identity pi = tau min log E_Q exp(|theta-a|^2/2tau^2) vs primitive quadrature", err < 1e-7, f"err={err:.2e}")

    # z0 = 0, no exposure: pi = -tau log E exp(-delta^2/2) <= (tau/2)E delta^2
    err, worst = 0.0, -np.inf
    for trial in range(200):
        tau = rng.uniform(0.5, 2)
        p, delta = rand_signal(6, scale=rng.uniform(0.1, 2)); delta = delta[:, 0]
        zer = np.zeros(6)
        pi = cara_identity(p, delta, zer, zer, tau)
        cl = -tau * np.log(p @ np.exp(-delta ** 2 / 2))
        err = max(err, abs(pi - cl)); worst = max(worst, pi - tau / 2 * p @ delta ** 2)
    check("C3.2 z0=0: pi = -tau log E exp(-delta^2/2)", err < 1e-8, f"err={err:.2e}")
    check("C3.2 z0=0: pi <= (tau/2)E delta^2", worst < 1e-12, f"max excess={worst:.2e}")
    tau, d = 1.1, 0.8
    p = np.array([.5, .5]); dl = np.array([d, -d]); zer = np.zeros(2)
    pi = cara_identity(p, dl, zer, zer, tau)
    check("C3.2 equality iff |delta| constant: symmetric binary, z0=0", abs(pi - tau * d * d / 2) < 1e-9, f"pi={pi:.10f}, tau d^2/2={tau*d*d/2:.10f}")
    pi2 = cara_identity(p, 0.5 + dl, zer, zer, tau)
    check("C3.2 symmetric binary, z0=0.5: strict", pi2 < tau * d * d / 2 - 1e-4, f"pi={pi2:.8f} < {tau*d*d/2:.8f}")

    # tilted bound and its use
    worst = -np.inf
    for trial in range(200):
        tau = rng.uniform(0.5, 2)
        p, delta = rand_signal(6, scale=rng.uniform(0.1, 2)); delta = delta[:, 0]
        z0 = rng.normal()
        zer = np.zeros(6)
        pi = cara_identity(p, z0 + delta, zer, zer, tau)
        q0 = p * np.exp(-z0 * delta); q0 /= q0.sum()
        b1 = -tau * np.log(q0 @ np.exp(-delta ** 2 / 2))
        b2 = tau / 2 * q0 @ delta ** 2
        b3 = tau / 2 * np.exp(abs(z0) * np.abs(delta).max()) * (p @ delta ** 2)
        worst = max(worst, pi - b1, b1 - b2, b2 - b3)
    check("P3.3 pi <= -tau log E_Q0 exp(-delta^2/2) <= (tau/2)E_Q0 delta^2 <= (tau/2)exp(|z0|D)E delta^2", worst < 1e-9, f"max violation={worst:.2e}")

    # Gaussian signal: closed form (tau/2) log(1+omega), any z0; discretise by Gauss-Hermite
    err = 0.0
    X, W = np.polynomial.hermite_e.hermegauss(80); W = W / W.sum()
    for tau, om, z0 in [(1.0, 0.3, 0.0), (0.7, 1.5, 0.8), (2.0, 0.05, -1.2)]:
        z = z0 + np.sqrt(om) * X; zer = np.zeros_like(z)
        pi = cara_identity(W, z, zer, zer, tau)
        err = max(err, abs(pi - tau / 2 * np.log(1 + om)))
        assert tau / 2 * np.log(1 + om) < tau / 2 * om
        assert tau / 2 * np.log(1 + om) > tau / 2 * om / (1 + om)
    check("C3.4 Gaussian: pi = (tau/2) log(1+omega) = tau*I(X;S), in ((tau/2)R^2, (tau/2)E Delta^2)", err < 1e-9, f"err={err:.2e}")
    # vector log det by Monte Carlo-free check: independent coordinates product rule + rotation invariance
    Om = np.array([[0.5, 0.2], [0.2, 0.3]])
    ld = 0.5 * np.log(np.linalg.det(np.eye(2) + Om)); ev = np.linalg.eigvalsh(Om)
    check("C3.4 vector: (1/2)logdet(I+Omega) = sum (1/2)log(1+lambda_i) <= (1/2)tr Omega",
          abs(ld - 0.5 * np.log(1 + ev).sum()) < 1e-14 and ld < 0.5 * np.trace(Om), f"{ld:.6f} < {0.5*np.trace(Om):.6f}")

    # Gaussian endowment with exposure e = e0 + beta*delta + eps, mean news n_s: formula
    err = 0.0
    X1, W1 = np.polynomial.hermite_e.hermegauss(40); W1 = W1 / W1.sum()
    for tau, om, z0, beta, se, bn in [(1.0, 0.4, 0.3, 0.0, 0.0, 0.7), (1.0, 0.4, 0.3, 0.5, 0.3, 0.0), (1.5, 0.8, -0.5, -0.3, 0.4, 0.4), (1.0, 0.5, 0.2, 2.0, 0.0, 0.0)]:
        D, E = np.meshgrid(np.sqrt(om) * X1, se * X1, indexing="ij")
        P = np.outer(W1, W1).ravel(); D = D.ravel(); E = E.ravel()
        z = z0 + D; e = 0.25 + beta * D + E; n = bn * D + 0.3 * E
        # n correlated with eps tilts eps mean only; variance unchanged
        pi = cara_identity(P, z, e, n, tau)
        cl = -tau / 2 * np.log(1 - (1 - beta / tau) ** 2 * om / (1 + om) - se ** 2 / tau ** 2)
        err = max(err, abs(pi - cl))
    check("P5.3 Gaussian exposure news: pi = -(tau/2)log(1-(1-beta/tau)^2 om/(1+om) - s_eps^2/tau^2)", err < 1e-8, f"err={err:.2e}")

    # crash-warning violation
    tau, z0, L, pc = 1.0, 1.0, 2.0, 0.05
    p = np.array([pc, 1 - pc]); delta = np.array([-L, pc * L / (1 - pc)]); zer = np.zeros(2)
    pi_id = cara_identity(p, z0 + delta, zer, zer, tau)
    pi_dir = cara_direct(p, z0 + delta, zer, zer, tau)
    law = tau / 2 * p @ delta ** 2
    check("E3.5 crash warning (z0=1, delta=-2 w.p. 0.05): pi > (tau/2)E delta^2", pi_id > law * 1.05 and abs(pi_id - pi_dir) < 1e-7,
          f"pi={pi_id:.6f}, law={law:.6f}, ratio={pi_id/law:.4f}")
    # third-order expansion  pi ~ (tau/2)(E d^2 - z0 E d^3)
    errs = []
    for eps in [0.2, 0.1, 0.05]:
        dd = eps * delta
        pi = cara_identity(p, z0 + dd, zer, zer, tau)
        errs.append(abs(pi - tau / 2 * (p @ dd ** 2 - z0 * p @ dd ** 3)) / eps ** 4)
    check("E3.5 expansion pi = (tau/2)(E d^2 - z0 E d^3) + O(eps^4)", max(errs) < 5 * min(errs) + 1e-9 and max(errs) < 50, f"err/eps^4={['%.3f' % x for x in errs]}")
    return pi_id, law

# ---------------------------------------------------------------------------
# Section 4. Smooth concave utility, small horizon, explicit remainder
# ---------------------------------------------------------------------------


def sec4():
    out = []
    gam = 3.0
    cases = {
        "CRRA(3)": dict(u=lambda x: x ** (1 - gam) / (1 - gam), u1=lambda x: x ** (-gam),
                        d2=lambda x: gam * x ** (-gam - 1), d3=lambda x: gam * (gam + 1) * x ** (-gam - 2),
                        d4=lambda x: gam * (gam + 1) * (gam + 2) * x ** (-gam - 3)),
        "CARA(2)": dict(u=lambda x: -np.exp(-2 * x) / 2, u1=lambda x: np.exp(-2 * x),
                        d2=lambda x: 2 * np.exp(-2 * x), d3=lambda x: 4 * np.exp(-2 * x), d4=lambda x: 8 * np.exp(-2 * x)),
        "quadratic": dict(u=lambda x: x - x * x / 4, u1=lambda x: 1 - x / 2, d2=lambda x: 0.5 + 0 * x,
                          d3=lambda x: 0 * x, d4=lambda x: 0 * x),
    }
    w = 1.0
    ps = np.array([0.2, 0.5, 0.3]); m = np.array([-0.9, 0.3, 0.7]); m0 = ps @ m; dl = m - m0
    mbar = np.abs(m).max()
    hs = [0.04, 0.02, 0.01, 0.005, 0.0025]
    allok, okfee, signok = True, True, True
    signs = set()
    for pxi, (name, c) in [(px, it) for px in (0.2, 0.8) for it in cases.items()]:
        xi = np.array([np.sqrt((1 - pxi) / pxi), -np.sqrt(pxi / (1 - pxi))]); pw = np.array([pxi, 1 - pxi])
        k3 = pw @ xi ** 3; xibar = np.abs(xi).max()
        assert abs(pw @ xi) < 1e-14 and abs(pw @ xi ** 2 - 1) < 1e-14
        name = f"{name}/k3={k3:+.1f}"
        tau = c["u1"](w) / c["d2"](w)
        c3 = c["d3"](w) / (6 * c["u1"](w))
        thbar = 1.5 * tau * mbar
        B = thbar * (hs[0] * mbar + np.sqrt(hs[0]) * xibar)
        pibar = 0.05
        grid = np.linspace(w - B - pibar, w + B, 2001)
        M4 = np.abs(c["d4"](grid[grid >= w - B])).max() / c["u1"](w)
        M3 = np.abs(c["d3"](grid)).max() / c["u1"](w)
        K1 = thbar ** 2 * mbar ** 2 / (2 * tau) + abs(c3) * thbar ** 3 * (3 * mbar + mbar ** 3) + M4 * thbar ** 4 * (mbar + xibar) ** 4 / 24
        Lb = 3 * abs(c3 * k3) * thbar ** 2
        K = 2 * K1 + tau * Lb ** 2 / 2
        for h in hs:
            def EU(th, ms, fee=0.0):
                X = h * ms + np.sqrt(h) * xi
                return pw @ c["u"](w - fee + th * X)

            def best(f, fee=0.0):
                r = minimize_scalar(lambda t: -f(t), bounds=(-thbar, thbar), method="bounded", options={"xatol": 1e-13})
                return -r.fun, r.x
            inf = sum(pp * best(lambda t, mm=mm: EU(t, mm))[0] for pp, mm in zip(ps, m))
            un = best(lambda t: sum(pp * EU(t, mm) for pp, mm in zip(ps, m)))[0]
            G = (inf - un) / c["u1"](w)
            lead = h * tau / 2 * ps @ dl ** 2
            third = h ** 1.5 * c3 * k3 * tau ** 3 * (3 * m0 * ps @ dl ** 2 + ps @ dl ** 3)
            err = abs(G - lead - third)
            ok = err <= K * h * h
            allok &= ok
            # fee
            def Phi(fee):
                return sum(pp * best(lambda t, mm=mm: EU(t, mm, fee))[0] for pp, mm in zip(ps, m)) - un
            pi = brentq(Phi, 0, pibar, xtol=1e-15)
            eta = (thbar * h * mbar + pi) / tau + M3 / 2 * (2 * thbar ** 2 * h * (1 + h * mbar ** 2) + 2 * pi ** 2)
            okfee &= abs(G / pi - 1) <= eta
            out.append((name, h, G, lead, third, err, K * h * h, pi, abs(G / pi - 1), eta))
            if not name.startswith("quadratic") and h <= 0.0025:
                signok &= np.sign(G - lead) == np.sign(third)
                signs.add(float(np.sign(third)))
    for r in out:
        print("    %-17s h=%.4f G=%.6e lead=%.6e third=%+.3e |err|=%.2e <= K h^2=%.2e | fee=%.6e |G/fee-1|=%.2e <= eta=%.2e" % r)
    check("T4.1 |G - (tau/2)hE d^2 - h^1.5 c3 k3 tau^3 (3 m0 E d^2 + E d^3)| <= K h^2 (CRRA, CARA, quadratic)", allok)
    check("L4.2 compensating fee: |G/pi - 1| <= eta", okfee)
    check("C4.3 sign of (G - law) equals sign of third-order coefficient for small h; both signs occur", signok and signs == {1.0, -1.0})
    # err/h^2 bounded (true second-order remainder)
    for name in dict.fromkeys(r[0] for r in out):
        rr = [r[5] / r[1] ** 2 for r in out if r[0] == name]
        print(f"    {name}: err/h^2 = {['%.3f' % x for x in rr]}")

# ---------------------------------------------------------------------------
# Section 5. Hedging demand
# ---------------------------------------------------------------------------


def sec5():
    err, worst, wns = 0.0, -np.inf, 0
    for trial in range(300):
        tau = rng.uniform(0.5, 2); d = 2; k = 6
        p, delta = rand_signal(k, d, scale=rng.uniform(0.1, 1.5))
        _, gam = rand_signal(k, d, scale=rng.uniform(0.0, 1.5)); gam = gam - p @ gam
        z0 = rng.normal(size=d); c0 = rng.normal(size=d)
        z = z0 + delta; cs = c0 + gam
        # objective theta.z - |theta+c|^2/(2 tau) + c.z ; informed max per state, uninformed constant theta
        def q(th, zz, cc):
            return th @ zz - (th + cc) @ (th + cc) / (2 * tau) + cc @ zz
        inf = sum(pp * q(tau * zz - cc, zz, cc) for pp, zz, cc in zip(p, z, cs))
        r = minimize(lambda th: -sum(pp * q(th, zz, cc) for pp, zz, cc in zip(p, z, cs)), np.zeros(d), method="BFGS", options={"gtol": 1e-12})
        V = inf + r.fun
        ed2 = p @ (delta ** 2).sum(1); eg2 = p @ (gam ** 2).sum(1); edg = p @ (delta * gam).sum(1)
        exact = tau / 2 * ed2 - edg + eg2 / (2 * tau)
        err = max(err, abs(V - exact))
        mink = tau / 2 * (np.sqrt(ed2) + np.sqrt(eg2) / tau) ** 2
        worst = max(worst, V - mink)
        wns += int((V <= tau / 2 * ed2 + 1e-12) != (eg2 <= 2 * tau * edg + 1e-12))
    check("T5.1 V = (tau/2)E|delta - gamma/tau|^2 (direct optimisation)", err < 1e-8, f"err={err:.2e}")
    check("T5.1 V <= (tau/2)(||delta|| + ||gamma||/tau)^2", worst < 1e-10, f"max excess={worst:.2e}")
    check("T5.1 Law I holds iff E|gamma|^2 <= 2 tau E[delta.gamma]", wns == 0, f"mismatches={wns}")
    # sharpness: gamma = -kappa tau delta
    tau, kap = 1.2, 0.7
    p, delta = rand_signal(5, 2); gam = -kap * tau * delta
    ed2 = p @ (delta ** 2).sum(1); eg2 = p @ (gam ** 2).sum(1); edg = p @ (delta * gam).sum(1)
    V = tau / 2 * ed2 - edg + eg2 / (2 * tau)
    check("T5.1 Minkowski bound attained at gamma = -kappa tau delta", abs(V - tau / 2 * (np.sqrt(ed2) + np.sqrt(eg2) / tau) ** 2) < 1e-12,
          f"V/law={(V/(tau/2*ed2)):.4f} = (1+kappa)^2={(1+kap)**2:.4f}")
    # CARA random exposure counterexample: Delta = 0
    X, W = np.polynomial.hermite_e.hermegauss(80); W = W / W.sum()
    errs = 0.0
    for tau, se, z0 in [(1.0, 0.5, 0.0), (1.0, 0.9, 0.7), (2.0, 1.0, -0.4)]:
        e = 0.3 + se * X
        z = np.full_like(e, z0); n = np.zeros_like(e)
        pi = cara_identity(W, z, e, n, tau)
        cl = -tau / 2 * np.log(1 - se ** 2 / tau ** 2)
        errs = max(errs, abs(pi - cl))
        assert cl >= se ** 2 / (2 * tau)
    check("E5.2 exposure-only signal (Delta=0): pi = -(tau/2) log(1 - s_e^2/tau^2) > 0", errs < 1e-8, f"err={errs:.2e}")
    # same counterexample from the primitive quadrature with a discrete exposure signal
    tau = 1.0; p = np.array([.5, .5]); e = np.array([0.6, -0.6]); z = np.array([0.4, 0.4]); n = np.zeros(2)
    d1 = cara_direct(p, z, e, n, tau); d2 = cara_identity(p, z, e, n, tau)
    # closed form for symmetric binary exposure +-s: pi = tau*min_t log E exp((t-a)^2/2tau^2), a = tau z -+ s  ->  s^2/(2 tau)
    check("E5.2 binary exposure +-s, Delta=0: pi = s^2/(2 tau) from primitive", abs(d1 - 0.18) < 1e-7 and abs(d2 - 0.18) < 1e-9, f"direct={d1:.8f}, identity={d2:.8f}")
    # lower bound pi >= Var_Q(a)/(2 tau)
    worst = -np.inf
    for trial in range(200):
        tau = rng.uniform(0.6, 2); k = 6
        p, delta = rand_signal(k, scale=0.6); z = rng.normal() + delta[:, 0]
        e = rng.normal(size=k) * 0.4; n = rng.normal(size=k) * 0.3
        a = tau * z - e
        lq = np.log(p) - n / tau - z ** 2 / 2; qq = np.exp(lq - logsumexp(lq))
        varq = qq @ a ** 2 - (qq @ a) ** 2
        pi = cara_identity(p, z, e, n, tau)
        A = np.abs(a - qq @ a).max(); M = A ** 2 / (2 * tau ** 2)
        upper = tau * np.log(1 + (np.exp(M) - 1) / M * varq / (2 * tau ** 2))
        worst = max(worst, varq / (2 * tau) - pi, pi - upper)
    check("T3.1(iii) Var_Q(a)/(2tau) <= pi <= tau log(1 + (e^M-1)/M * Var_Q(a)/(2tau^2))", worst < 1e-10, f"max violation={worst:.2e}")

# ---------------------------------------------------------------------------
# Section 6. Information bounds
# ---------------------------------------------------------------------------


def sec6():
    worst = -np.inf; eqerr = 0.0
    for trial in range(500):
        k = rng.integers(2, 7)
        x = np.sort(rng.uniform(-1, 2, k)); q = rng.dirichlet(np.ones(k)); pp = rng.dirichlet(np.ones(k) * rng.uniform(0.3, 3))
        dlt = (pp - q) @ x
        kl = np.sum(pp * np.log(pp / q)); chi = np.sum((pp - q) ** 2 / q)
        var0 = q @ x ** 2 - (q @ x) ** 2
        worst = max(worst, dlt ** 2 - var0 * chi, dlt ** 2 - (x[-1] - x[0]) ** 2 * kl / 2, kl - np.log1p(chi))
        # affine likelihood ratio => equality in the chi-square bound
        t = rng.uniform(-0.9, 0.9) / np.abs(x - q @ x).max()
        pa = q * (1 + t * (x - q @ x))
        eqerr = max(eqerr, abs(((pa - q) @ x) ** 2 - var0 * np.sum((pa - q) ** 2 / q)))
    check("P6.1 delta^2 <= Var_0(X) chi^2, delta^2 <= (b-a)^2 KL/2, KL <= log(1+chi^2)", worst < 1e-12, f"max violation={worst:.2e}")
    check("P6.1 equality iff likelihood ratio affine in X", eqerr < 1e-12, f"err={eqerr:.2e}")

    # complete market, log utility
    worst, errr, errs = -np.inf, 0.0, 0.0
    for trial in range(300):
        k = rng.integers(2, 6); ns = 4
        w = rng.dirichlet(np.ones(ns)); P = rng.dirichlet(np.ones(k) * rng.uniform(0.3, 3), size=ns); q = w @ P
        ell = P / q
        I = w @ np.sum(P * np.log(ell), axis=1)
        chi = np.sum((P - q) ** 2 / q, axis=1)
        r = lambda t: t * np.log(t) - t + 1 - (t - 1) ** 2 / 2
        errr = max(errr, abs(I - 0.5 * w @ chi - w @ np.sum(q * r(ell), axis=1)))
        V = 1 - np.exp(-I)
        ED = w @ chi
        worst = max(worst, I - w @ np.log1p(chi), w @ np.log1p(chi) - np.log1p(ED), V - ED / (1 + ED),
                    (I - 0.5 * ED) - 0.5 * w @ np.sum(q * np.where(ell < 1, (1 - ell) ** 2, 0), axis=1))
        # chi^2 = max squared Sharpe ratio: maximise (E_p Y)^2/Var_q(Y) numerically
        i = 0
        Y = P[i] / q - 1
        sh = ((P[i] @ Y) ** 2) / (q @ Y ** 2 - (q @ Y) ** 2)
        Yr = rng.normal(size=(200, k)); Yr = Yr - (Yr @ q)[:, None]
        shr = ((Yr @ P[i]) ** 2) / ((Yr ** 2) @ q)
        errs = max(errs, abs(sh - chi[i]), max(0, shr.max() - chi[i]))
        # direct log-optimal wealth: growth = KL
        res = minimize(lambda b: -(P[i] @ np.log(np.exp(b) / np.exp(b).sum() / q)), np.zeros(k), method="BFGS")
        errs = max(errs, abs(-res.fun - np.sum(P[i] * np.log(ell[i]))))
    check("T6.2 log utility, complete market: I - (1/2)E chi^2 = E r(l); growth = KL; chi^2 = max Sharpe^2", errr < 1e-12 and errs < 1e-6, f"err={errr:.2e},{errs:.2e}")
    check("T6.2 I <= E log(1+chi^2) <= log(1+E Delta^2); V <= tau E Delta^2/(1+E Delta^2); excess <= (1/2)E[(1-l)^2; l<1]", worst < 1e-12, f"max violation={worst:.2e}")
    # sharpness: ratio V / ((tau/2) E Delta^2) -> 2
    ratios = []
    for qv, a in [(0.9, 0.01), (0.99, 1e-3), (0.999, 1e-4), (0.9999, 1e-5)]:
        p1 = 1.0; p2 = (qv - a) / (1 - a)
        def kl(pv):
            s = 0.0
            for u, v in [(pv, qv), (1 - pv, 1 - qv)]:
                if u > 0:
                    s += u * np.log(u / v)
            return s
        I = a * kl(p1) + (1 - a) * kl(p2)
        ED = a * (p1 - qv) ** 2 / (qv * (1 - qv)) + (1 - a) * (p2 - qv) ** 2 / (qv * (1 - qv))
        ratios.append((1 - np.exp(-I)) / (0.5 * ED))
    check("E6.3 sure-thing signal: V/((tau/2)E Delta^2) -> 2", ratios[-1] > 1.999 and all(np.diff(ratios) > 0) and max(ratios) < 2, f"ratios={['%.5f' % x for x in ratios]}")
    # symmetric binary q=1/2: monetary value below the law with equality at full revelation; growth above
    ds = np.linspace(0.01, 0.5, 50)
    H = lambda pv: -(pv * np.log(pv) + (1 - pv) * np.log1p(-pv)) if pv < 1 else 0.0
    I = np.array([np.log(2) - H(0.5 + d) for d in ds]); V = 1 - np.exp(-I)
    check("E6.3 symmetric binary, q=1/2: V <= 2d^2 <= I, V = 1/2 at d=1/2", np.all(V <= 2 * ds ** 2 + 1e-15) and np.all(I >= 2 * ds ** 2) and abs(V[-1] - 0.5) < 1e-15,
          f"min(2d^2-V)={np.min(2*ds**2-V):.2e}")

    # Fisher / van Trees
    tau = 1.0
    # Gaussian prior N(0,v), S = M + sigma*noise
    v = 0.8
    X, W = np.polynomial.hermite_e.hermegauss(100); W = W / W.sum()
    mgrid = np.sqrt(v) * X
    s = np.linspace(-25, 25, 20001); ds_ = s[1] - s[0]
    out = []
    for kind, scale in [("gauss", 0.9), ("logistic", 0.6)]:
        if kind == "gauss":
            f = lambda x: np.exp(-x ** 2 / (2 * scale ** 2)) / np.sqrt(2 * np.pi * scale ** 2)
            J = 1 / scale ** 2
        else:
            f = lambda x: 0.25 / scale / np.cosh(x / (2 * scale)) ** 2
            J = 1 / (3 * scale ** 2)
        L = f(s[:, None] - mgrid[None, :])           # (s, m)
        marg = L @ W
        post_mean = (L @ (W * mgrid)) / np.maximum(marg, 1e-300)
        Ed2 = np.sum(marg * post_mean ** 2) * ds_
        bound = v - 1 / (J + 1 / v)
        out.append((kind, Ed2, bound, v * v * J))
    check("P6.4 van Trees: E delta^2 <= v - 1/(J+1/v) <= v^2 J; equality for the Gaussian experiment",
          abs(out[0][1] - out[0][2]) < 1e-6 and out[1][1] < out[1][2] - 1e-4 and all(o[2] <= o[3] for o in out),
          f"gauss: {out[0][1]:.6f} vs {out[0][2]:.6f}; logistic: {out[1][1]:.6f} < {out[1][2]:.6f}")


if __name__ == "__main__":
    sec2_constrained(); sec2_hetero(); sec2_quadutility()
    sec3(); sec4(); sec5(); sec6()
    n = len(RESULTS)
    print(f"\n{sum(RESULTS)}/{n} checks passed")
    sys.exit(0 if all(RESULTS) else 1)
