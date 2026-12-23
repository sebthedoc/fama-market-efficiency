"""Exact value of an arbitrary stationary-precision deviation: Kalman filter on
(w, e, eps, flow) followed by the discounted LQ Riccati equation."""
import numpy as np, math
from scipy.optimize import minimize_scalar


def common(E, s):
    Pm = E.al2 * s + E.Q
    return Pm, 1 - s / Pm, s * Pm / (Pm - s)          # prior var, gain, noise var of the report


def filt(E, eq, s, si, tol=1e-15, itmax=200000):
    """Posterior cov Sig, prior cov Pm of X=(w,e,eps,f) for a deviator with own
    stationary error si (finer: report + extra channel; coarser: report + noise)."""
    al = E.al; Pc, K, R = common(E, s)
    lam, phi = eq['lam'], eq['phi']
    N = eq['N']; bm = eq['beta'] * (N - 1) / N; th = 1 - lam * bm
    F = np.array([[al * th, al * K, 0, 0], [0, al * (1 - K), 0, 0], [0, 0, 0, 0], [bm, 0, 0, 0]], float)
    # noises (eta, eps, u)
    B = np.array([[K, K, -al * lam], [1 - K, -K, 0], [0, 1, 0], [0, 0, 1]], float)
    Qn = B @ np.diag([E.Q, R, E.S]) @ B.T
    H = []; Rm = []
    flow = [0, 0, 0, 1]
    finer = si < s * (1 - 1e-13)
    y = [1, 1, 1, 0]
    if abs(si / s - 1) <= 1e-13:
        H = [y, flow]; Rm = [0.0, 0.0]
    elif finer:
        # extra independent channel with precision 1/Rx: si = Pi Rt/(Pi+Rt)
        Pi = E.al2 * si + E.Q; Rt = si * Pi / (Pi - si)
        Rx = 1 / (1 / Rt - 1 / R)
        H = [y, [1, 1, 0, 0], flow]; Rm = [0.0, Rx, 0.0]
    else:
        Pi = E.al2 * si + E.Q
        if si >= E.V0 * (1 - 1e-12):
            H = [flow]; Rm = [0.0]
        else:
            Rt = si * Pi / (Pi - si)
            H = [y, flow]; Rm = [Rt - R, 0.0]
    H = np.array(H, float); Rm = np.diag(Rm)
    CovX = np.diag([eq['gam'], s, R, 0.0])
    CovX[3, 3] = bm * bm * eq['gam'] + E.S
    Sig = np.zeros((4, 4))
    for it in range(itmax):
        Pm = F @ Sig @ F.T + Qn
        Sh = H @ Pm @ H.T + Rm
        if bm == 0 or abs(bm) < 1e-300:
            pass
        G = np.linalg.solve(Sh, H @ Pm).T
        new = Pm - G @ H @ Pm
        new = (new + new.T) / 2
        if np.max(np.abs(new - Sig)) < tol * (np.max(np.abs(Pm))):
            Sig = new; break
        Sig = new
    Pm = F @ Sig @ F.T + Qn
    return F, Sig, Pm, CovX, th


class Dev:
    def __init__(self, E, eq, s, si):
        self.E, self.eq, self.s, self.si = E, eq, s, si
        F, Sig, Pm, CovX, th = filt(E, eq, s, si)
        self.F, self.th = F, th
        self.S1 = CovX - Sig          # cov of first estimate
        self.Sn = Pm - Sig            # cov of estimate innovations
        self.G = np.array([-E.al * eq['lam'], 0, 0, 0])
        self.h = np.array([th, 1.0, 0, 0])

    def riccati(self, tau):
        E = self.E; q = E.q; F, G, h = self.F, self.G, self.h
        m = self.eq['lam'] + tau
        P = np.zeros((4, 4))
        # value iteration accelerated by policy iteration
        z = h / (2 * m)
        for it in range(100):
            Fc = F + np.outer(G, z)
            r = np.outer(h, z); r = (r + r.T) / 2 - m * np.outer(z, z)
            M = math.sqrt(q) * Fc
            X = r.copy(); Mk = M.copy()
            for _ in range(60):
                X = X + Mk.T @ X @ Mk; Mk = Mk @ Mk
                if np.max(np.abs(Mk)) < 1e-17:
                    break
            P = (X + X.T) / 2
            znew = (h / 2 + q * F.T @ P @ G) / (m - q * G @ P @ G)
            if np.max(np.abs(znew - z)) < 1e-15 * (1 + np.max(np.abs(z))):
                z = znew; break
            z = znew
        return P

    def gross(self, tau):
        P = self.riccati(tau); q = self.E.q
        return ((1 - q) * np.sum(P * self.S1) + q * np.sum(P * self.Sn)) / self.E.D

    def value(self):
        """max over capacity of gross - kT."""
        E = self.E
        f = lambda lt: -(self.gross(1 / (2 * math.exp(lt) * E.D)) - E.k * math.exp(lt))
        T0 = self.eq['T']
        r = minimize_scalar(f, bounds=(math.log(T0) - 4, math.log(T0) + 4), method='bounded',
                            options=dict(xatol=1e-9))
        return -r.fun, math.exp(r.x)
