"""Independent private signals at generic costs: exact best responses to finite-dimensional
symmetric linear profiles, and the best-response hierarchy.

Model (continuous time, stationary): d mu = -a mu dt + sqrt(Sig) dW; insider j observes
dy_j = mu dt + tau^{-1/2} dW_j; order flow dY = sum_j x_j dt + sig dB; p = E[mu | Y];
payoff <x (mu - p) - x^2/(2T)> - k T - chi tau with survival weight nu e^{-nu t}.

A profile of dimension K is (F, G, c): d zeta_j = F zeta_j dt + G dy_j,
x_j = c'(zeta_j - E[zeta_j | Y]).
"""
import math
import numpy as np
from scipy.linalg import solve_continuous_are as care, solve_continuous_lyapunov as lyap, block_diag, svd, eigvals


class Model:
    def __init__(s, a, Sig, sig, nu, N):
        s.a, s.Sig, s.sig, s.nu, s.N, s.n = a, Sig, sig, nu, N, N - 1


def market(m, tau, F, G, c):
    """Public filter of (mu, Z), Z = sum of the private statistics."""
    K = len(c); N = m.N
    A = np.zeros((K + 1, K + 1)); A[0, 0] = -m.a; A[1:, 0] = N * G; A[1:, 1:] = F
    Q = np.zeros((K + 1, K + 1)); Q[0, 0] = m.Sig; Q[1:, 1:] = np.outer(G, G) * N / tau
    ct = np.r_[0.0, c]
    R = care(A.T, ct.reshape(-1, 1), Q, np.array([[m.sig ** 2]]))
    Kp = R @ ct / m.sig ** 2
    res = np.abs(A @ R + R @ A.T + Q - np.outer(R @ ct, R @ ct) / m.sig ** 2).max()
    return dict(A=A, R=R, Kp=Kp, lam=Kp[0], V=R[0, 0], ct=ct, res=res)


def profile_stats(m, tau, T, F, G, c, mk=None):
    mk = mk or market(m, tau, F, G, c)
    N = m.N
    Xid = lyap(F, -np.outer(G, G) * (1 - 1 / N) / tau)
    Ex2 = c @ (mk['R'][1:, 1:] / N ** 2 + Xid) @ c
    rev = mk['lam'] * m.sig ** 2 / N
    return dict(rev=rev, Ex2=Ex2, U=rev - Ex2 / (2 * T), lam=mk['lam'], V=mk['V'], mk=mk)


def path_cov(m, tau, F, G, c, mk):
    """Stationary covariance of (mu, zeta_i, Z_{-i}, pi) when everybody follows the profile."""
    K = len(c); n = m.n; d = 3 * K + 2
    i_mu, i_z, i_Z, i_p = 0, slice(1, K + 1), slice(K + 1, 2 * K + 1), slice(2 * K + 1, d)
    A = np.zeros((d, d)); L = np.zeros((d, 4))            # noises W, W_i, sum W_j (j != i), B
    A[0, 0] = -m.a; L[0, 0] = math.sqrt(m.Sig)
    A[i_z, 0] = G; A[i_z, i_z] = F; L[i_z, 1] = G / math.sqrt(tau)
    A[i_Z, 0] = n * G; A[i_Z, i_Z] = F; L[i_Z, 2] = G * math.sqrt(n / tau)
    flow = np.zeros(d); flow[i_z] = c; flow[i_Z] = c; flow[i_p] = -mk['ct']
    A[i_p, i_p] = mk['A']; A[i_p, :] += np.outer(mk['Kp'], flow); L[i_p, 3] = mk['Kp'] * m.sig
    C = lyap(A, -L @ L.T)
    idx = np.r_[0, np.arange(K + 1, 2 * K + 1), np.arange(2 * K + 1, d)]     # (mu, Z_{-i}, pi)
    return C[np.ix_(idx, idx)], C


def best_response(m, tau, T, F, G, c, tau_own=None, T_own=None, mk=None, Cpath=None):
    """Exact best response of one insider to the profile (F, G, c) played by the others and
    assumed by the market. Returns value, feedback, the private part of the response, residuals."""
    tau_own = tau if tau_own is None else tau_own
    T_own = T if T_own is None else T_own
    mk = mk or market(m, tau, F, G, c)
    K = len(c); n, N, nu = m.n, m.N, m.nu; d = K + 1
    ct = mk['ct']
    A0 = np.zeros((d, d)); A0[0, 0] = -m.a; A0[1:, 0] = n * G; A0[1:, 1:] = F
    Q0 = np.zeros((d, d)); Q0[0, 0] = m.Sig; Q0[1:, 1:] = np.outer(G, G) * n / tau
    Cm = np.zeros((2, d)); Cm[0, 0] = 1.0; Cm[1, :] = ct
    Vn = np.diag([1 / tau_own, m.sig ** 2])
    R = care(A0.T, Cm.T, Q0, Vn)
    Kf = R @ Cm.T @ np.linalg.inv(Vn)
    res_f = np.abs(A0 @ R + R @ A0.T + Q0 - Kf @ Vn @ Kf.T).max()
    # control on X = (hhat, pi)
    AX = np.zeros((2 * d, 2 * d))
    AX[:d, :d] = A0
    AX[d:, :d] = np.outer(mk['Kp'], ct)
    AX[d:, d:] = mk['A'] - (n / N) * np.outer(mk['Kp'], ct)
    B = np.r_[np.zeros(d), mk['Kp']]
    Gn = np.zeros((2 * d, 2)); Gn[:d, :] = Kf; Gn[d:, 1] = mk['Kp']
    NX = Gn @ Vn @ Gn.T
    q = np.zeros(2 * d); q[0] = 1.0; q[d] = -1.0
    r = 1 / (2 * T_own)
    Ac = AX - nu / 2 * np.eye(2 * d)
    Pi = care(Ac, B.reshape(-1, 1), np.zeros((2 * d, 2 * d)), np.array([[r]]), s=(-q / 2).reshape(-1, 1))
    P = -Pi
    Lfb = (q + 2 * P @ B) / (2 * r)
    res_c = np.abs(nu * P - AX.T @ P - P @ AX - r * np.outer(Lfb, Lfb)).max()
    stab = np.max(np.real(eigvals(Ac + np.outer(B, Lfb))))
    if Cpath is None:
        Cpath, _ = path_cov(m, tau, F, G, c, mk)
    C0 = Cpath.copy(); C0[:d, :d] -= R
    U = nu * np.trace(P @ C0) + np.trace(P @ NX)
    Fn = A0 - np.outer(Kf[:, 0], np.eye(d)[0]) - np.outer(Kf[:, 1], ct + Lfb[:d])
    return dict(U=U, L=Lfb, P=P, R=R, Kf=Kf, F=Fn, G=Kf[:, 0].copy(), c=Lfb[:d].copy(),
                res_f=res_f, res_c=res_c, stab=stab, mk=mk, AX=AX, B=B, NX=NX, C0=C0)


def hankel(F, G, c):
    """Hankel singular values of c'(s - F)^{-1} G (zero ones signal a non-minimal realization)."""
    Wc = lyap(F, -np.outer(G, G)); Wo = lyap(F.T, -np.outer(c, c))
    ev = np.sort(np.abs(np.real(eigvals(Wc @ Wo))))[::-1]
    return np.sqrt(ev)


def balance(F, G, c, tol=0.0):
    """Balanced realization; directions with Hankel singular value <= tol * largest are dropped."""
    Wc = lyap(F, -np.outer(G, G)); Wo = lyap(F.T, -np.outer(c, c))
    Wc = (Wc + Wc.T) / 2; Wo = (Wo + Wo.T) / 2
    ec, Uc = np.linalg.eigh(Wc); ec = np.maximum(ec, 0)
    Lc = Uc * np.sqrt(ec)
    M = Lc.T @ Wo @ Lc; M = (M + M.T) / 2
    es, Us = np.linalg.eigh(M); o = np.argsort(es)[::-1]; es = np.maximum(es[o], 0); Us = Us[:, o]
    hs = np.sqrt(es)
    keep = hs > max(tol, 1e-300) * hs[0]
    k = int(keep.sum())
    Tm = Lc @ Us[:, :k] / np.sqrt(hs[:k])                 # x = Tm xb
    Ti = (np.sqrt(hs[:k])[:, None] * 0 + 1) * (Us[:, :k].T @ np.linalg.pinv(Lc)) * np.sqrt(hs[:k])[:, None]
    return Ti @ F @ Tm, Ti @ G, Tm.T @ c, hs


def marginal_costs(m, tau, T, F, G, c, mk, Cpath, h=1e-4):
    """k = dU/dT_own and chi = dU/dtau_own of the best-response value (central, fourth order)."""
    def dU(fun, x):
        f = lambda e: fun(x * math.exp(e))
        return (8 * (f(h) - f(-h)) - (f(2 * h) - f(-2 * h))) / (12 * h) / x
    k = dU(lambda t: best_response(m, tau, T, F, G, c, T_own=t, mk=mk, Cpath=Cpath)['U'], T)
    chi = dU(lambda t: best_response(m, tau, T, F, G, c, tau_own=t, mk=mk, Cpath=Cpath)['U'], tau)
    return k, chi


def hierarchy(m, tau, T, K_max=12, start=None, tol=1e-13, verbose=False):
    """Iterated exact best responses from a one-dimensional profile. Step K reports the exact gain
    eps_K of the best response against the K-dimensional profile."""
    if start is None:
        start = (np.array([[-(m.a + math.sqrt(m.a ** 2 + tau * m.Sig))]]), np.array([1.0]), np.array([0.5 * T]))
    F, G, c = start; out = []
    for it in range(K_max):
        mk = market(m, tau, F, G, c)
        ps = profile_stats(m, tau, T, F, G, c, mk)
        Cp, _ = path_cov(m, tau, F, G, c, mk)
        br = best_response(m, tau, T, F, G, c, mk=mk, Cpath=Cp)
        hs = hankel(F, G, c)
        rec = dict(K=len(c), eps=br['U'] - ps['U'], U=ps['U'], Ubr=br['U'], lam=ps['lam'], V=ps['V'], Ex2=ps['Ex2'],
                   rev=ps['rev'], hankel=hs, res=max(mk['res'], br['res_f'], br['res_c']), stab=br['stab'],
                   F=F, G=G, c=c, mk=mk, Cp=Cp)
        out.append(rec)
        if verbose:
            print(f"K={rec['K']:2d} eps={rec['eps']:+.3e} U={rec['U']:.12f} lam={rec['lam']:.12f} V={rec['V']:.12f} "
                  f"res={rec['res']:.1e} hankel_min/max={hs[-1]/hs[0]:.1e}", flush=True)
        F, G, c, _ = balance(br['F'], br['G'], br['c'], tol)
    return out
