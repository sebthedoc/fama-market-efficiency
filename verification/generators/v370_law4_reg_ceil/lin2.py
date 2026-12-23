"""Linearised filter around the a=0 score profile rho_{L,M}; units Sigma=sigma_z=1."""
import numpy as np
from numpy.polynomial import chebyshev as Ch
from scipy.linalg import solve_continuous_lyapunov as lyap

def quad(L, M, nq=4000):
    # Gauss-Legendre on [-L,L] and on the two layers [L, L+w], w = 9/sqrt(M)
    w = 9.0 / np.sqrt(M)
    x, wt = np.polynomial.legendre.leggauss(nq)
    xs, ws = [], []
    for (lo, hi) in [(-L - w, -L), (-L, L), (L, L + w)]:
        xs.append(0.5 * (hi - lo) * x + 0.5 * (hi + lo)); ws.append(0.5 * (hi - lo) * wt)
    e = np.concatenate(xs); wq = np.concatenate(ws)
    rho = np.exp(-0.5 * M * np.maximum(np.abs(e) - L, 0.0) ** 2)
    wq = wq * rho; wq /= wq.sum()
    return e, wq

def system(L, M, n, nq=4000):
    e, w = quad(L, M, nq)
    G = e.max()
    t = e / G
    Vd = Ch.chebvander(t, n)                         # values of T_0..T_n
    dV = np.stack([Ch.chebval(t, Ch.chebder(np.eye(n + 1)[j])) / G for j in range(n + 1)], axis=1)
    Q, R = np.linalg.qr(np.sqrt(w)[:, None] * Vd)
    Rinv = np.linalg.inv(R)
    P = Vd @ Rinv; dP = dV @ Rinv                    # orthonormal polys and derivatives at nodes
    E = lambda f: w @ f
    P = P[:, 2:]; dP = dP[:, 2:]   # drop constants and the conserved mode e
    Ed = E(dP)                                       # E0[psi']
    s = -E(e[:, None] * dP)
    A = -(dP * w[:, None]).T @ dP + np.outer(Ed, Ed)
    cv = E(P + e[:, None] * dP)                      # E0[(e psi)']
    N = (P * w[:, None]).T @ dP - np.outer(Ed, cv)
    U1 = M * np.sign(e) * np.maximum(np.abs(e) - L, 0.0)
    absU = np.abs(U1)
    return dict(e=e, w=w, P=P, dP=dP, s=s, A=A, N=N, cv=cv, absU=absU)

def solve(L, M, n=60, nq=4000, iters=4000, tol=1e-13):
    S = system(L, M, n, nq)
    A, N, s, cv = S['A'], S['N'], S['s'], S['cv']
    Gbar = np.linalg.solve(A, -s)
    e, w = S['e'], S['w']
    V = w @ e ** 2; m4 = w @ e ** 4
    gbar = S['P'] @ Gbar
    err_mean = np.max(np.abs(gbar - (V - e ** 2) / 2))
    Q0 = N @ np.outer(Gbar, Gbar) @ N.T
    C = np.zeros_like(A); hist = []
    for it in range(iters):
        Cn = lyap(A, -(N @ C @ N.T + Q0))
        d = np.max(np.abs(Cn - C)); C = Cn; hist.append(d)
        if d < tol: break
    varc = cv @ C @ cv
    R0 = w @ S['absU']                               # int |rho0'|
    R1 = w @ (S['absU'] * (V - e ** 2) / 2)
    return dict(V=V, m4=m4, c1=cv @ Gbar, varc=varc, err_mean=err_mean, it=it, last=hist[-1],
                R0=R0, R1=R1, V1=(V * V - m4) / 2)

if __name__ == '__main__':
    for M in [8, 20, 50, 200, 1000, 5000]:
        for n in [30, 50, 80]:
            r = solve(1.0, M, n)
            print(M, n, 'V=%.6f c1=%.6f(-V) varc=%.8f kappa2=%.6f  errmean=%.1e it=%d last=%.1e' %
                  (r['V'], r['c1'], r['varc'], r['varc'] / 1.0, r['err_mean'], r['it'], r['last']))
    print('4/45 =', 4 / 45)
