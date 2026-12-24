"""Core routines for the solved joint-budget benchmark.

One discrete-time economy: batch interval D, announcement rate nu, OU
fundamental (a, Sig), noise intensity sig, research cost chi per unit of
precision rate, capacity rent k, fixed charge f, N insiders sharing one report
of stationary error s.

Everything is float64 except where an `mp` context is passed.
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import math
import numpy as np
from scipy.optimize import brentq, minimize_scalar


class Econ:
    def __init__(self, a, Sig, sig, D, nu, chi, k, f=0.0):
        self.a, self.Sig, self.sig, self.D, self.nu = a, Sig, sig, D, nu
        self.chi, self.k, self.f = chi, k, f
        self.al = math.exp(-a * D)
        self.al2 = self.al ** 2
        self.Q = Sig * (1 - self.al2) / (2 * a) if a > 0 else Sig * D
        self.S = sig * sig * D
        self.q = math.exp(-nu * D)
        self.c1 = self.q * self.al2
        self.V0 = Sig / (2 * a) if a > 0 else math.inf

    # research
    def iota(self, s):
        return self.al2 * s + self.Q - s

    def rho(self, s):
        return (self.Q - (1 - self.al2) * s) / (self.D * s * (self.al2 * s + self.Q))

    def gmax(self, s):
        return self.V0 - s

    # ---------------- stationary trading equilibrium ----------------
    def parts(self, g, s):
        gam = self.al2 * g + self.iota(s)
        phi = g / gam
        y = 1 - phi
        vr = math.sqrt(self.k / (2 * gam))
        return gam, phi, y, vr

    def gap_resid(self, g, s, N):
        gam, phi, y, vr = self.parts(g, s)
        return (1 - y * (N + 1) / N - 2 * vr
                - 2 * self.c1 * phi * (y / N) * (phi - vr) / (1 - self.c1 * phi * phi))

    def solve_gap(self, s, N):
        gm = self.gmax(s)
        if not gm > 2 * self.k:
            return None
        lo, hi = gm * 1e-14, gm * (1 - 1e-15)
        if self.gap_resid(hi, s, N) <= 0:
            return None
        return brentq(self.gap_resid, lo, hi, args=(s, N), xtol=1e-17, rtol=1e-15, maxiter=500)

    def eq(self, s, N):
        """Full stationary symmetric equilibrium object, or None."""
        g = self.solve_gap(s, N)
        if g is None:
            return None
        gam, phi, y, vr = self.parts(g, s)
        S, D, k, c1 = self.S, self.D, self.k, self.c1
        beta = math.sqrt(S * (gam - g) / (gam * g))
        lam = y / beta
        bi = beta / N
        tau = vr / bi                       # 1/(2 T D)
        T = 1 / (2 * tau * D)
        th = 1 - lam * beta * (N - 1) / N
        A = bi * (phi - vr) / (1 - c1 * phi * phi)
        m = beta * g / D
        V = s + g
        H = (self.Q - (1 - self.al2) * V) / D
        oper = m * (1 - math.sqrt(2 * k * gam) / g)   # N * pi_N
        R = self.rho(s)
        return dict(g=g, s=s, N=N, gam=gam, phi=phi, y=y, vr=vr, beta=beta, lam=lam,
                    bi=bi, tau=tau, T=T, Ttot=N * T, th=th, A=A, m=m, V=V, H=H,
                    oper=oper, R=R, W=oper - self.chi * R,
                    X=bi * bi * gam / D ** 2, Ge=g * g / gam)

    # ---------------- best response of one insider ----------------
    def riccati(self, tau, lam, th):
        """Smaller root of 4 c1 lam^2 A^2 - 4(lam+tau-c1 tau th^2)A + th^2 = 0."""
        c1 = self.c1
        b = lam + tau - c1 * tau * th * th
        disc = b * b - c1 * lam * lam * th * th
        # stable form of the smaller root
        return th * th / (2 * (b + math.sqrt(max(disc, 0.0))))

    def br_slope(self, tau, lam, th):
        A = self.riccati(tau, lam, th)
        c1 = self.c1
        return th * (1 - 2 * c1 * lam * A) / (2 * (lam + tau - c1 * lam * lam * A)), A

    def dev_payoff(self, T, e):
        """Best payoff per unit time of a deviator with capacity T against e."""
        tau = 1 / (2 * T * self.D)
        A = self.riccati(tau, e['lam'], e['th'])
        Gam = e['gam'] * (1 - self.c1 * e['phi'] ** 2)
        return A * Gam / self.D - self.k * T

    def lin_payoff(self, z, T, e):
        """Payoff of the linear rule x = z w with capacity T against e (exact)."""
        tau = 1 / (2 * T * self.D)
        lam, th, c1 = e['lam'], e['th'], self.c1
        cl = c1 * (th - lam * z) ** 2
        if cl >= 1:
            return -math.inf
        A = (th * z - (lam + tau) * z * z) / (1 - cl)
        Gam = e['gam'] * (1 - c1 * e['phi'] ** 2)
        return A * Gam / self.D - self.k * T

    # ---------------- club and entry ----------------
    def W(self, s, N):
        e = self.eq(s, N)
        return None if e is None else e['W']

    def club(self, N, ngrid=400):
        """Maximizer of W_N over s in (0, V0-2k). Returns (s*, W*, eq) or None."""
        smax = self.V0 - 2 * self.k
        if smax <= 0:
            return None
        ss = np.linspace(smax * 1e-4, smax * (1 - 1e-6), ngrid)
        ws = np.array([self.W(s, N) if self.W(s, N) is not None else -np.inf for s in ss])
        best = None
        # refine every interior local maximum of the grid
        for j in range(1, ngrid - 1):
            if ws[j] >= ws[j - 1] and ws[j] >= ws[j + 1] and np.isfinite(ws[j]):
                r = minimize_scalar(lambda s: -self.W(s, N), bounds=(ss[j - 1], ss[j + 1]),
                                    method='bounded', options=dict(xatol=1e-14))
                if best is None or -r.fun > best[1]:
                    best = (r.x, -r.fun)
        if best is None:
            return None
        s = self.polish_s(best[0], N)
        e = self.eq(s, N)
        return s, e['W'], e

    def dW(self, s, N):
        """dW_N/ds by implicit differentiation of the gap equation (analytic in s)."""
        e = self.eq(s, N)
        g = e['g']
        hg, hs = g * 1e-6, s * 1e-6
        Dg = (self.gap_resid(g + hg, s, N) - self.gap_resid(g - hg, s, N)) / (2 * hg)
        Ds = (self.gap_resid(g, s + hs, N) - self.gap_resid(g, s - hs, N)) / (2 * hs)
        dgds = -Ds / Dg

        def oper(gv, sv):
            gam = self.al2 * gv + self.iota(sv)
            beta = math.sqrt(self.S * (gam - gv) / (gam * gv))
            return beta * gv / self.D * (1 - math.sqrt(2 * self.k * gam) / gv) - self.chi * self.rho(sv)
        Og = (oper(g + hg, s) - oper(g - hg, s)) / (2 * hg)
        Os = (oper(g, s + hs) - oper(g, s - hs)) / (2 * hs)
        return Os + Og * dgds

    def polish_s(self, s, N):
        """Root of dW/ds near s."""
        lo, hi = s * (1 - 1e-4), s * (1 + 1e-4)
        try:
            if self.dW(lo, N) * self.dW(hi, N) < 0:
                return brentq(self.dW, lo, hi, args=(N,), xtol=1e-16, rtol=2e-15)
        except Exception:
            pass
        return s

    def entry(self, Nmax=400):
        """Free-entry outcome: largest N with u_N >= f. Returns dict."""
        out = []
        for N in range(1, Nmax + 1):
            c = self.club(N)
            if c is None or c[1] <= 0:
                break
            out.append((N, c[0], c[1] / N, c[2]))
            if c[1] / N < self.f:
                break
        Ns = [o for o in out if o[2] >= self.f]
        if not Ns:
            return dict(N=0, table=out)
        N, s, u, e = Ns[-1]
        nxt = [o for o in out if o[0] == N + 1]
        return dict(N=N, s=s, u=u, eq=e, u_next=(nxt[0][2] if nxt else 0.0), table=out)

    # ---------------- solvency floors of the same economy ----------------
    def Hrate(self, V, P0=None):
        if P0 is None:
            P0 = V
        return (self.Q + self.al2 * (1 - self.q) * P0 - (1 - self.c1) * V) / self.D

    def Xi(self, G, H, k=None):
        """max_{0<=M<=c} M (1 - sqrt(2k/(G - D M^2/sig^2)))."""
        k = self.k if k is None else k
        if G <= 0 or H <= 0:
            return 0.0
        D, sig = self.D, self.sig
        c = sig * math.sqrt(H * G / (G + D * H))
        if k == 0:
            return c

        def val(M):
            Ge = G - D * M * M / sig ** 2
            return M * (1 - math.sqrt(2 * k / Ge))

        def dval(M):
            Ge = G - D * M * M / sig ** 2
            return 1 - math.sqrt(2 * k) * G * Ge ** -1.5
        if G <= 2 * k:
            return 0.0
        if dval(c) >= 0:
            return val(c)
        M = brentq(dval, 0.0, c, xtol=1e-16)
        return val(M)

    def Phi(self, V, chi=None, k=None, P0=None):
        """sup_s [Xi(V-s, H(V)) - chi rho(s)] (the valid solvency envelope)."""
        chi = self.chi if chi is None else chi
        H = self.Hrate(V, P0)
        if H <= 0:
            return -math.inf
        if chi == 0:
            return self.Xi(V, H, k)
        kk = self.k if k is None else k
        hi = V - 2 * kk
        if hi <= 0:
            return -math.inf
        fun = lambda s: -(self.Xi(V - s, H, k) - chi * self.rho(s))
        ss = np.linspace(hi * 1e-6, hi * (1 - 1e-9), 60)
        vs = [fun(s) for s in ss]
        j = int(np.argmin(vs))
        r = minimize_scalar(fun, bounds=(ss[max(j - 1, 0)], ss[min(j + 1, 59)]), method='bounded',
                            options=dict(xatol=1e-13))
        return -min(r.fun, vs[j])

    def floor(self, F, chi=None, k=None, P0=None, ngrid=600):
        """Smallest V with Phi(V) >= F; inf if none."""
        Vtop = self.V0 if P0 is None else max(self.V0, P0)
        if not math.isfinite(Vtop):
            Vtop = 50.0
        Vs = np.linspace(Vtop * 1e-5, Vtop * (1 - 1e-9), ngrid)
        prev = None
        for V in Vs:
            p = self.Phi(V, chi, k, P0) - F
            if p >= 0:
                if prev is None:
                    return V
                return brentq(lambda v: self.Phi(v, chi, k, P0) - F, prev, V, xtol=1e-13)
            prev = V
        return math.inf

    def Psi(self, V, s):
        g = V - s
        H = self.Hrate(V)
        return (self.sig * math.sqrt(H) * (math.sqrt(g / (g + self.D * H)) - math.sqrt(2 * self.k / g))
                - self.chi * self.rho(s))

    def condM(self, V, s):
        g = V - s
        return g ** 4 >= 2 * self.k * (g + self.D * self.Hrate(V)) ** 3


# ====================================================================
# Transition (unseasoned) equilibrium: prior error P0 = s + g0, deadline nu > 0.
# ====================================================================
class Transition:
    def __init__(self, E, N, s, g0, K=None):
        assert E.q < 1
        self.E, self.N, self.s, self.g0 = E, N, s, g0
        self.io = E.iota(s) if s > 0 else E.Q
        self.K = K or int(math.ceil(36.0 / (E.nu * E.D)))

    def step(self, gam, g, A1, tau):
        E, N = self.E, self.N
        beta = math.sqrt(E.S * (gam - g) / (gam * g))
        y = 1 - g / gam
        lam = y / beta
        bi = beta / N
        th = 1 - y * (N - 1) / N
        F = bi * (2 * (lam + tau) - 2 * E.c1 * A1 * lam * lam) - th * (1 - 2 * E.c1 * A1 * lam)
        A = th * bi - (lam + tau) * bi * bi + E.c1 * A1 * (g / gam) ** 2
        return F, A, beta, lam, bi, th

    def solve_g(self, gam, A1, tau):
        f = lambda g: self.step(gam, g, A1, tau)[0]
        return brentq(f, gam * 1e-13, gam * (1 - 1e-13), xtol=1e-18, rtol=1e-15, maxiter=300)

    def tail(self, tau):
        """Stationary equilibrium for a given cost parameter tau."""
        E = self.E
        if self.io <= 0:
            return 0.0, 1 / (4 * tau * (1 - E.c1)), 1 / (2 * tau), 0.0
        gm = self.io / (1 - E.al2) if E.al2 < 1 else None

        def res(g):
            gam = E.al2 * g + self.io
            beta = math.sqrt(E.S * (gam - g) / (gam * g))
            y = 1 - g / gam
            lam = y / beta
            bi = beta / self.N
            th = 1 - y * (self.N - 1) / self.N
            A = (th * bi - (lam + tau) * bi * bi) / (1 - E.c1 * (g / gam) ** 2)
            return bi * (2 * (lam + tau) - 2 * E.c1 * A * lam * lam) - th * (1 - 2 * E.c1 * A * lam), A, bi, lam
        hi = gm * (1 - 1e-13) if gm else 1e6
        g = brentq(lambda x: res(x)[0], hi * 1e-13, hi, xtol=1e-18, rtol=1e-15, maxiter=500)
        _, A, bi, lam = res(g)
        return g, A, bi, lam

    def vres(self, gprev, gcur, Anext, tau):
        """Vectorised FOC value and value-coefficient recursion."""
        E, N = self.E, self.N
        gam = E.al2 * gprev + self.io
        beta = np.sqrt(E.S * (gam - gcur) / (gam * gcur))
        y = 1 - gcur / gam
        lam = y / beta
        bi = beta / N
        th = 1 - y * (N - 1) / N
        F = bi * (2 * (lam + tau) - 2 * E.c1 * Anext * lam * lam) - th * (1 - 2 * E.c1 * Anext * lam)
        A = th * bi - (lam + tau) * bi * bi + E.c1 * Anext * (gcur / gam) ** 2
        return F, A

    def path(self, tau, tol=1e-13, itmax=200):
        """Sparse Newton on the block-tridiagonal system in (g_t, A_t), t = 1..K,
        closed by A_{K+1} = A_K (the weight of period K is q^K < 1e-15)."""
        E, K = self.E, self.K
        last = getattr(self, '_last', None)
        if last is None:
            te = tau
            for _ in range(30):
                try:
                    g, A = self._guess(te)
                    g, A = self._newton(te, g, A, tol, itmax)
                    break
                except (RuntimeError, ValueError):
                    te *= 4.0
            else:
                raise RuntimeError('no starting point for the path')
            last = (te, g, A)
        t0, g, A = last
        if t0 != tau:
            n = 1
            while True:
                try:
                    gg, AA = g.copy(), A.copy()
                    for j in range(1, n + 1):
                        tj = math.exp(math.log(t0) + (math.log(tau) - math.log(t0)) * j / n)
                        gg, AA = self._newton(tj, gg, AA, tol, itmax)
                    g, A = gg, AA
                    break
                except RuntimeError:
                    n *= 2
                    if n > 256:
                        raise
        self._last = (tau, g.copy(), A.copy())
        gamK = E.al2 * g[K - 1] + self.io
        betaK = math.sqrt(E.S * (gamK - g[K]) / (gamK * g[K]))
        lamK = (1 - g[K] / gamK) / betaK
        return g, A, (g[K], A[K], betaK / self.N, lamK)

    def _newton(self, tau, g, A, tol, itmax):
        import scipy.sparse as sp
        from scipy.sparse.linalg import spsolve
        E, K = self.E, self.K
        g, A = g.copy(), A.copy()
        idx = np.arange(K)

        def resid(g, A):
            An = np.append(A[2:K + 1], A[K])
            F, Ar = self.vres(g[:-1], g[1:], An, tau)
            return F, A[1:K + 1] - Ar

        def feasible(g, A):
            return (np.all(g[1:] > 0) and np.all(g[1:] < E.al2 * g[:-1] + self.io)
                    and np.all(A[1:K + 1] >= 0))
        F, R2 = resid(g, A)
        nrm = max(np.max(np.abs(F)), np.max(np.abs(R2) / np.maximum(1.0, np.abs(A[1:K + 1]))))
        for it in range(itmax):
            if nrm < tol:
                break
            gp, gc, An = g[:-1], g[1:], np.append(A[2:K + 1], A[K])
            gam = E.al2 * gp + self.io
            hp = 1e-7 * gp
            hc = np.minimum(1e-7 * gc, 0.01 * (gam - gc))
            ha = 1e-7 * np.maximum(np.abs(An), 1e-12)
            dFp, dAp = [(x1 - x0) / (2 * hp) for x1, x0 in zip(self.vres(gp + hp, gc, An, tau), self.vres(gp - hp * 0, gc, An, tau))]
            dFp, dAp = dFp * 2, dAp * 2      # one-sided in g_{t-1} keeps gam > g_t
            dFc, dAc = [(x1 - x0) / (2 * hc) for x1, x0 in zip(self.vres(gp, gc + hc, An, tau), self.vres(gp, gc - hc, An, tau))]
            dFa, dAa = [(x1 - x0) / (2 * ha) for x1, x0 in zip(self.vres(gp, gc, An + ha, tau), self.vres(gp, gc, An - ha, tau))]
            rows, cols, vals = [], [], []

            def add(r, c, v, mask=None):
                if mask is not None:
                    r, c, v = r[mask], c[mask], v[mask]
                rows.append(r); cols.append(c); vals.append(v)
            m_prev = idx >= 1
            ca = np.where(idx <= K - 2, 2 * idx + 3, 2 * idx + 1)   # column of A_{t+1} (A_K at the end)
            add(2 * idx, 2 * idx - 2, dFp, m_prev)
            add(2 * idx, 2 * idx, dFc)
            add(2 * idx, ca, dFa)
            add(2 * idx + 1, 2 * idx - 2, -dAp, m_prev)
            add(2 * idx + 1, 2 * idx, -dAc)
            add(2 * idx + 1, ca, -dAa)
            add(2 * idx + 1, 2 * idx + 1, np.ones(K))
            J = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(2 * K, 2 * K))
            rhs = np.empty(2 * K)
            rhs[0::2], rhs[1::2] = F, R2
            dx = spsolve(J, -rhs)
            step = 1.0
            stalled = False
            while True:
                g2, A2 = g.copy(), A.copy()
                g2[1:] += step * dx[0::2]
                A2[1:K + 1] += step * dx[1::2]
                if feasible(g2, A2):
                    F2, R22 = resid(g2, A2)
                    n2 = max(np.max(np.abs(F2)), np.max(np.abs(R22) / np.maximum(1.0, np.abs(A2[1:K + 1]))))
                    if n2 < nrm:
                        break
                    if step < 1e-3:
                        stalled = True
                        break
                step *= 0.5
                if step < 1e-12:
                    raise RuntimeError('Newton line search failed')
            if stalled:
                if nrm < 1e-8:
                    break
                raise RuntimeError('path Newton stalled at %g' % nrm)
            g, A, F, R2, nrm = g2, A2, F2, R22, n2
        else:
            raise RuntimeError('path Newton did not converge: %g' % nrm)
        self.iters = it
        A[K + 1] = A[K]
        return g, A

    def _guess(self, tau):
        E, K = self.E, self.K
        A = np.full(K + 2, 0.0)
        g = np.empty(K + 1)
        g[0] = self.g0
        acc_g, acc_A, cnt = np.zeros(K + 1), np.zeros(K + 2), 0
        for it in range(24):
            for t in range(1, K + 1):
                gam = E.al2 * g[t - 1] + self.io
                g[t] = self.solve_g(gam, A[t + 1], tau)
            Anew = A.copy()
            for t in range(K, 0, -1):
                gam = E.al2 * g[t - 1] + self.io
                Anew[t] = self.step(gam, g[t], Anew[t + 1], tau)[1]
                if t == K:
                    Anew[K + 1] = Anew[K]
                    Anew[t] = self.step(gam, g[t], Anew[t + 1], tau)[1]
            A = 0.5 * (A + Anew)
            A[K + 1] = A[K]
        for t in range(1, K + 1):
            gam = E.al2 * g[t - 1] + self.io
            g[t] = self.solve_g(gam, A[t + 1], tau)
        return g, A

    def stats(self, tau):
        E, K, N = self.E, self.K, self.N
        g, A, (gT, AT, biT, lamT) = self.path(tau)
        q, D = E.q, E.D
        w = (1 - q) * q ** np.arange(K)          # weights of periods 1..K
        wt = q ** K                                 # tail weight
        gam = E.al2 * g[:-1] + self.io
        gg = g[1:]
        beta = np.sqrt(E.S * (gam - gg) / (gam * gg))
        bi = beta / N
        gamT = E.al2 * gT + self.io
        V = self.s + np.sum(w * gg) + wt * gT
        m = (np.sum(w * beta * gg) + wt * N * biT * gT) / D
        Xi_ = (np.sum(w * bi * bi * gam) + wt * biT * biT * gamT) / D ** 2
        h = (np.sum(w * (gam - gg)) + wt * (gamT - gT)) / D
        # FOC residuals along the path
        res = max(abs(self.step(gam[t - 1], g[t], A[t + 1], tau)[0]) for t in range(1, K + 1))
        # value from the recursion
        lam = (1 - gg / gam) / beta
        B = q * AT * (E.al2 * lamT ** 2 * E.S + self.io) / (1 - q)
        for t in range(K, 0, -1):
            B = q * (A[t + 1] * (E.al2 * lam[t - 1] ** 2 * E.S + self.io) + B)
        val = (1 - q) * (A[1] * gam[0] + B) / D       # gross of the capacity rent
        return dict(g=g, A=A, V=V, m=m, X=Xi_, H=h, res=res, val=val, gT=gT, tau=tau,
                    beta=beta, gam=gam, w=w)

    def solve(self):
        """Capacity fixed point: T^2 = X_i/(2k)."""
        E = self.E

        def r(lt):
            tau = math.exp(lt)
            st = self.stats(tau)
            T = 1 / (2 * tau * E.D)
            return math.log(st['X'] / (2 * E.k)) - 2 * math.log(T)
        # bracket
        lt = math.log(max(math.sqrt(E.k / (2 * max(self.g0, 1e-9))), 1e-6))
        lo, hi = lt - 1, lt + 1
        for _ in range(40):
            if r(lo) * r(hi) < 0:
                break
            lo -= 1; hi += 1
        lt = brentq(r, lo, hi, xtol=1e-14, rtol=1e-14)
        st = self.stats(math.exp(lt))
        st['T'] = 1 / (2 * st['tau'] * E.D)
        st['capres'] = st['X'] / (2 * st['T'] ** 2) - E.k
        return st
