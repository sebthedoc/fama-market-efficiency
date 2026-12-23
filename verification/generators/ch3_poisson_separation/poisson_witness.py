#!/usr/bin/env python3
"""
Witness search for the Poisson-pool separation bounds (floating point).

It only proposes the piecewise-constant deviations and multipliers. Nothing here
is part of a proof: verify_poisson_separation.py certifies the inequality for the
proposed witness in outward-rounded interval arithmetic.
"""

import math
import numpy as np
import mpmath as mp
from scipy.optimize import brentq, minimize
from scipy.special import ndtr

mp.mp.dps = 50
mp.iv.dps = 50

_GL_NODES, _GL_WEIGHTS = np.polynomial.legendre.leggauss(16)


def phi_pdf(x):
    return math.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)


def v_obs_pois(z):
    if z >= 1.0:
        return 1.0
    return z * (1.0 - math.log(z) / 3.0)


def make_w_buckets(edges_w):
    M = len(edges_w) - 1
    p_m = np.empty(M, dtype=np.float64)
    mu_m = np.empty(M, dtype=np.float64)
    for m in range(M):
        a, b = float(edges_w[m]), float(edges_w[m + 1])
        if math.isinf(b):
            p_m[m] = 2.0 * float(ndtr(-a))
            mu_m[m] = 2.0 * phi_pdf(a)
        else:
            p_m[m] = 2.0 * (float(ndtr(b)) - float(ndtr(a)))
            mu_m[m] = 2.0 * (phi_pdf(a) - phi_pdf(b))
    return p_m, mu_m


def solve_u_lb_quad(z, I1, Lam1, I2_eff, tail_pen=0.0):
    """
    Solve z >= sqrt(2)*I1 - sqrt(2)*tail_pen - sqrt(2)*Lam1*U - sqrt(2*I2_eff*U)
    for the tightest lower bound U in [0, 1].
    """
    c = math.sqrt(2.0) * (I1 - tail_pen) - z
    if c <= 0.0:
        return 0.0
    a = math.sqrt(2.0) * Lam1
    b = math.sqrt(2.0 * max(I2_eff, 0.0))
    if b <= 1e-15:
        return min(1.0, c / a) if a > 0.0 else 1.0
    if a <= 1e-15:
        y = c / b
    else:
        y = (-b + math.sqrt(b * b + 4.0 * a * c)) / (2.0 * a)
    return min(1.0, max(0.0, y * y))


def exact_bound_a_terms(u_mat, edges_t, p_m, mu_m):
    """Exact closed-form (et_int, mu1, I2_k) per time bucket k."""
    K, M = u_mat.shape
    dt = np.diff(edges_t)
    et_int = np.exp(-edges_t[:-1]) - np.exp(-edges_t[1:])
    mu1 = u_mat @ mu_m
    B_prev = np.zeros(M, dtype=np.float64)
    I2_k = np.empty(K, dtype=np.float64)
    for k in range(K):
        uk = u_mat[k]
        u2 = uk * uk
        dtk = float(dt[k])
        tk = float(edges_t[k])
        x = (u2 - 1.0) * dtk
        ratio = np.empty(M, dtype=np.float64)
        small = np.abs(x) < 1e-7
        ratio[small] = dtk * (1.0 + 0.5 * x[small] + (x[small] ** 2) / 6.0)
        x_ns = np.clip(x[~small], -70.0, 70.0)
        ratio[~small] = np.expm1(x_ns) / (u2[~small] - 1.0)
        exp_arg = np.clip(B_prev - tk, -70.0, 70.0)
        I2_k[k] = float(np.sum(p_m * u2 * np.exp(exp_arg) * ratio))
        B_prev = B_prev + u2 * dtk
    return et_int, mu1, I2_k


def eval_bound_a(u_mat, lam_k, om_k, edges_t, p_m, mu_m, z):
    et_int, mu1, I2_k = exact_bound_a_terms(u_mat, edges_t, p_m, mu_m)
    om_norm = om_k / float(np.sum(et_int * om_k))
    I1 = float(np.sum(et_int * mu1))
    Lam1 = float(np.sum(et_int * lam_k))
    V_k = np.maximum(I2_k + et_int * (-2.0 * lam_k * mu1 + lam_k * lam_k), 0.0)
    I2_w = float(np.sum(V_k / om_norm))
    return solve_u_lb_quad(z, I1, Lam1, I2_w)


def optimize_bound_a(z, edges_t, edges_w, init_tuple=None):
    """Optimize Theorem A: free nonincreasing lambda_k, free nonincreasing omega_k, 2D PWC u."""
    p_m, mu_m = make_w_buckets(edges_w)
    K = len(edges_t) - 1
    M = len(edges_w) - 1
    t_mid = 0.5 * (edges_t[:-1] + edges_t[1:])
    w_rep = np.array([
        0.5 * (edges_w[m] + (edges_w[m] + 1.0 if math.isinf(edges_w[m + 1]) else edges_w[m + 1]))
        for m in range(M)
    ])
    psi0 = np.tanh(1.4 * w_rep)
    psi0 /= math.sqrt(float(np.sum(p_m * psi0 * psi0)))

    def pack(u, lam, om):
        dl = np.empty(K)
        dl[-1] = max(lam[-1], 1e-6)
        dl[:-1] = np.maximum(lam[:-1] - lam[1:], 1e-6)
        do = np.empty(K)
        do[-1] = max(om[-1], 1e-6)
        do[:-1] = np.maximum(om[:-1] - om[1:], 1e-6)
        return np.concatenate([np.log(np.maximum(u, 1e-5)).ravel(), np.log(dl), np.log(do)])

    def unpack(x):
        u = np.exp(np.clip(x[:K * M], -12.0, 2.5)).reshape(K, M)
        dl = np.exp(np.clip(x[K * M:K * M + K], -12.0, 3.0))
        do = np.exp(np.clip(x[K * M + K:], -12.0, 3.0))
        lam = np.cumsum(dl[::-1])[::-1]
        om = np.cumsum(do[::-1])[::-1]
        return u, lam, om

    def obj(x):
        u, lam, om = unpack(x)
        return -eval_bound_a(u, lam, om, edges_t, p_m, mu_m, z)

    starts = []
    if init_tuple is not None:
        u0, lam0, om0 = init_tuple[0], init_tuple[1].copy(), init_tuple[2].copy()
        for k in range(K - 2, -1, -1):
            lam0[k] = max(lam0[k], lam0[k + 1])
        starts.append((u0, lam0, om0))

    for a0 in [0.65, 0.95, 1.35, 1.90]:
        for dec in [0.05, 0.25]:
            u0 = np.outer(a0 * np.exp(-dec * t_mid), psi0)
            lam0 = 0.70 * (u0 @ mu_m)
            for k in range(K - 2, -1, -1):
                lam0[k] = max(lam0[k], lam0[k + 1])
            om0 = np.exp(-0.20 * t_mid)
            starts.append((u0, lam0, om0))

    best_u = 0.0
    best = None
    for u0, lam0, om0 in starts:
        # First check feasibility: if sqrt(2)*I1 <= z, scale up u0
        et_int, mu1, _ = exact_bound_a_terms(u0, edges_t, p_m, mu_m)
        s2I1 = math.sqrt(2.0) * float(np.sum(et_int * mu1))
        if s2I1 <= z * 1.02:
            scale = (z * 1.15) / max(s2I1, 1e-6)
            u0 = u0 * scale
            lam0 = lam0 * scale
        res = minimize(obj, pack(u0, lam0, om0), method="L-BFGS-B",
                       options={"maxiter": 220, "ftol": 1e-12})
        u, lam, om = unpack(res.x)
        val = eval_bound_a(u, lam, om, edges_t, p_m, mu_m, z)
        if val > best_u:
            best_u = val
            best = (u, lam, om)
    return best_u, best


def eval_bound_b(u_mat, lam_k, om_k, z0_k, edges_t, p_m, mu_m, z):
    """
    Theorem B (Exact Log-Normal Tail-Split CS + Sub-Gaussian Donsker-Varadhan):
      For odd u(tau, w) >= 0 on w > 0, split L_tau = L_tau 1_{Z <= z0} + L_tau 1_{Z > z0}.
      - Main term (CS): sqrt(E_P(tau)) * sqrt(E_w[u^2 e^B Phi(z0-2s) - 2 u lam |w| Phi(z0-s)] + lam^2)
      - Tail term (DV): 2 m_+(tau) sqrt(2 D_KL^+(tau)), using exact Jensen MGF E[e^{theta hat_p}] <= e^{theta^2/2}.
    """
    K, M = u_mat.shape
    et_int = np.exp(-edges_t[:-1]) - np.exp(-edges_t[1:])
    om_norm = om_k / float(np.sum(et_int * om_k))
    mu1 = u_mat @ mu_m
    I1 = float(np.sum(et_int * mu1))
    Lam1 = float(np.sum(et_int * lam_k))

    B_prev = np.zeros(M, dtype=np.float64)
    I2_w = 0.0
    I_tail = 0.0

    for k in range(K):
        tk, tk1 = float(edges_t[k]), float(edges_t[k + 1])
        dtk = tk1 - tk
        uk = u_mat[k]
        u2 = uk * uk
        lam = float(lam_k[k])
        z0 = float(z0_k[k])
        log_u = np.log(np.maximum(uk, 1e-300))

        # 16-point Gauss-Legendre quadrature on [tk, tk1]
        tau_q = 0.5 * (tk + tk1) + 0.5 * dtk * _GL_NODES
        w_q = 0.5 * dtk * _GL_WEIGHTS * np.exp(-tau_q)

        # B(tau_q, m) shape (Q, M)
        B_q = B_prev[None, :] + (tau_q - tk)[:, None] * u2[None, :]
        s_q = np.sqrt(np.maximum(B_q, 0.0))

        p1 = ndtr(z0 - s_q)
        p2 = ndtr(z0 - 2.0 * s_q)
        # Main variance density v_in(tau_q)
        v_in = np.sum(
            p_m[None, :] * u2[None, :] * np.exp(np.clip(B_q, -100.0, 200.0)) * p2
            - 2.0 * mu_m[None, :] * uk[None, :] * lam * p1,
            axis=1,
        ) + lam * lam
        v_in = np.maximum(v_in, 0.0)
        I2_w += float(np.sum(w_q * v_in)) / om_norm[k]

        # Tail DV density T_DV(tau_q)
        pt = ndtr(s_q - z0)
        phi_t = np.exp(-0.5 * (s_q - z0) ** 2) / math.sqrt(2.0 * math.pi)
        m_plus = 0.5 * np.sum(p_m[None, :] * uk[None, :] * pt, axis=1)
        ea_log = 0.5 * np.sum(
            p_m[None, :] * uk[None, :] * (pt * (log_u[None, :] + 0.5 * B_q) + s_q * phi_t),
            axis=1,
        )
        t_dv = np.zeros_like(m_plus)
        pos = m_plus > 1e-300
        dkl = np.maximum(ea_log[pos] / m_plus[pos] - np.log(m_plus[pos]), 0.0)
        t_dv[pos] = 2.0 * m_plus[pos] * np.sqrt(2.0 * dkl)
        I_tail += float(np.sum(w_q * t_dv))

        B_prev = B_prev + u2 * dtk

    return solve_u_lb_quad(z, I1, Lam1, I2_w, tail_pen=I_tail)


def optimize_bound_b(z, edges_t, edges_w, init_u=None, fast=False):
    """Optimize Theorem B over (u_{k,m}, monotone lam_k, monotone om_k, z0_k)."""
    p_m, mu_m = make_w_buckets(edges_w)
    K = len(edges_t) - 1
    M = len(edges_w) - 1
    t_mid = 0.5 * (edges_t[:-1] + edges_t[1:])
    w_rep = np.array([
        0.5 * (edges_w[m] + (edges_w[m] + 1.0 if math.isinf(edges_w[m + 1]) else edges_w[m + 1]))
        for m in range(M)
    ])
    psi0 = np.tanh(1.4 * w_rep)
    psi0 /= math.sqrt(float(np.sum(p_m * psi0 * psi0)))

    def pack(u, lam, om, z0):
        dl = np.empty(K)
        dl[-1] = max(lam[-1], 1e-6)
        dl[:-1] = np.maximum(lam[:-1] - lam[1:], 1e-6)
        do = np.empty(K)
        do[-1] = max(om[-1], 1e-6)
        do[:-1] = np.maximum(om[:-1] - om[1:], 1e-6)
        return np.concatenate([np.log(np.maximum(u, 1e-5)).ravel(), np.log(dl), np.log(do), z0])

    def unpack(x):
        u = np.exp(np.clip(x[:K * M], -10.0, 2.2)).reshape(K, M)
        dl = np.exp(np.clip(x[K * M:K * M + K], -10.0, 2.5))
        do = np.exp(np.clip(x[K * M + K:K * M + 2 * K], -10.0, 2.5))
        z0 = np.clip(x[K * M + 2 * K:], 0.5, 6.0)
        lam = np.cumsum(dl[::-1])[::-1]
        om = np.cumsum(do[::-1])[::-1]
        return u, lam, om, z0

    def obj(x):
        u, lam, om, z0 = unpack(x)
        return -eval_bound_b(u, lam, om, z0, edges_t, p_m, mu_m, z)

    starts = []
    if init_u is not None:
        u0 = init_u.copy()
        lam0 = 0.70 * (u0 @ mu_m)
        for k in range(K - 2, -1, -1):
            lam0[k] = max(lam0[k], lam0[k + 1])
        starts.append((u0, lam0, np.exp(-0.20 * t_mid), np.full(K, 3.2)))

    grid = [(1.1, 0.20, 3.3), (1.6, 0.35, 3.7)] if fast else [
        (0.75, 0.12, 3.1), (1.15, 0.22, 3.4), (1.65, 0.35, 3.7), (2.15, 0.50, 3.5)
    ]
    for a0, dec, z0_val in grid:
        u0 = np.outer(a0 * np.exp(-dec * t_mid), psi0)
        lam0 = 0.75 * (u0 @ mu_m)
        for k in range(K - 2, -1, -1):
            lam0[k] = max(lam0[k], lam0[k + 1])
        om0 = np.exp(-0.25 * t_mid)
        starts.append((u0, lam0, om0, np.full(K, z0_val)))

    best_u = 0.0
    best = None
    maxiter = 75 if fast else 130
    for u0, lam0, om0, z0 in starts:
        et_int = np.exp(-edges_t[:-1]) - np.exp(-edges_t[1:])
        s2I1 = math.sqrt(2.0) * float(np.sum(et_int * (u0 @ mu_m)))
        if s2I1 <= z * 1.05:
            sc = (z * 1.25) / max(s2I1, 1e-6)
            u0 = u0 * sc
            lam0 = lam0 * sc
        res = minimize(obj, pack(u0, lam0, om0, z0), method="L-BFGS-B",
                       options={"maxiter": maxiter, "ftol": 1e-11})
        u, lam, om, z0_opt = unpack(res.x)
        val = eval_bound_b(u, lam, om, z0_opt, edges_t, p_m, mu_m, z)
        if val > best_u:
            best_u = val
            best = (u, lam, om, z0_opt)
    return best_u, best
