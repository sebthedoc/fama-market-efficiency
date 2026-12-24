"""No-profitable-round-trip condition Q <= 0 on the computed lot-corner paths
(Sigma = a = 0, s = 0, Sigma_0 = sigma = nu = 1) and the synthetic counterexample.

For each path: the sufficient certificate max_t c1*lam_t/lam_{t+1} - (2 - theta_t^2)
and the largest eigenvalue of the quadratic form Q truncated to K periods in the
weighted norm. A stationary tail is appended beyond the computed horizon.
"""
import numpy as np
from jbs_core import Econ, Transition


def form_top(q, al, lam, th, K):
    L = np.r_[lam, np.full(max(0, K - len(lam)), lam[-1])][:K]
    Th = np.r_[th, np.full(max(0, K - len(th)), th[-1])][:K]
    X = np.eye(K); w = np.zeros(K); M = np.zeros((K, K))
    for t in range(K):
        row = Th[t] * w - L[t] * X[t]
        M += q ** t * 0.5 * (np.outer(X[t], row) + np.outer(row, X[t]))
        w = al * row
    D = q ** (-np.arange(K) / 2)
    return np.linalg.eigvalsh(D[:, None] * M * D[None, :])[-1]


def path(E, N, st):
    g = st['g']; gam = E.al2 * g[:-1]; gg = g[1:]
    y = 1 - gg / gam; beta = np.sqrt(E.S * (gam - gg) / (gam * gg)); lam = y / beta
    return lam, 1 - y * (N - 1) / N


fails = 0
print("lot corner, k = 1e-8, N = 1")
for D in (0.08, 0.04, 0.02, 0.01):
    E = Econ(0.0, 0.0, 1.0, D, 1.0, 0.0, 1e-8)
    st = Transition(E, 1, 0.0, 1.0).solve()
    lam, th = path(E, 1, st)
    cert = (E.c1 * lam[:-1] / lam[1:] - (2 - th[:-1] ** 2)).max()
    top = form_top(E.q, E.al, lam, th, min(len(lam), 400))
    fails += top > 1e-10
    print(f" D={D}: V={st['V']:.5f} lam range [{lam.min():.4f},{lam.max():.4f}] certificate={cert:+.4f} form_top={top:+.3e}")
print("lot corner, D = 0.04")
for k in (0.002, 0.01, 0.05):
    for N in (1, 2, 3):
        E = Econ(0.0, 0.0, 1.0, 0.04, 1.0, 0.0, k)
        st = Transition(E, N, 0.0, 1.0).solve()
        lam, th = path(E, N, st)
        cert = (E.c1 * lam[:-1] / lam[1:] - (2 - th[:-1] ** 2)).max()
        top = form_top(E.q, E.al, lam, th, min(len(lam), 400))
        fails += top > 1e-10
        print(f" k={k} N={N}: V={st['V']:.4f} certificate={cert:+.4f} form_top={top:+.3e}")
print("synthetic one-period drop lam_1 = 1, lam_t = 0.1 (t >= 2), theta = 1, alpha = q = 0.99")
lam = np.r_[1.0, np.full(199, 0.1)]; th = np.ones(200)
top = form_top(0.99, 0.99, lam, th, 200)
print(f" form_top={top:+.4f} (positive: a profitable round trip exists)")
fails += not top > 0
print("failures:", fails)
raise SystemExit(1 if fails else 0)
