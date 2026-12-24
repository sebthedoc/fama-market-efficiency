#!/usr/bin/env python3
"""
Strict outward-rounded mpmath.iv (dps = 80) certification of the
2-pole filtered-mu Q-invisible upper bound for Witness 5
  (C = 0.05, I = [0.18, 0.22], tau = 0.10, a = 0.3, Sigma = 1, k = 0.05, f = 0.20).

Model (2-pole filtered-mu, Q-invisible):
  dZ_t = F Z_t dt + G dW_t,   mu_t = Z_{t,0},   xi_t = Z_{t,1},
  F = [[-a, 0], [gamma, -gamma]],   G = [[Sigma], [0]],   c = [b, c2]^T,
  x_t = c^T (Z_t - Z_hat_t),   dQ_t = x_t dt + Sigma dB_t.

Certification pipeline (zero floating-point handwaving):
  1. Solve Witness 5 primitives (v0, T, w, J(w)) in mpmath (dps=120) and wrap in mpmath.iv (dps=80).
  2. Certify the UNIQUE symmetric positive-definite stabilizing solution P* of the 2x2 CARE
       R(P) = F P + P F^T + G G^T - (1/Sigma^2) P c c^T P = 0
     using the Krawczyk interval Newton operator in mpmath.iv (dps=80):
       K(X) = p_tilde - Y R(p_tilde) + (I - Y J(X)) (X - p_tilde)  subsetneq  int(X).
     Strictly verify P11 > 0, det(P) > 0, tr(Fe) < 0, det(Fe) > 0.
  3. Certify the two Lyapunov equations (M_F exact triangular; M_Fe via Krawczyk linear solver)
     and two linear systems (aI - F)^{-1} L and (d_v I - Fe^T)^{-1} c in mpmath.iv (dps=80),
     yielding rigorous enclosures of ||k_u||^2, <k_u, k_v>, J_u, shortfall sf = J(w) - J_u.
  4. Independent high-precision cross-check of ||k_u||^2 and <k_u, k_v> via mpmath.quad + expm.
  5. Strict outward-rounded enclosure of M(2-pole, v=0.22) via simultaneous diagonalization
     of the 2D Gaussian covariances and an endpoint-safe monotone Riemann sum (N_panels=50,000,
     plus comparison against N_panels=200,000 check if requested).
  6. Compare certified strict ceil(UB) against the pure x^w bound (0.0113903941123224),
     the 1D u* bound (0.0109932730257588), and the LB floor (0.0048386700609468).
"""
import math
import time
import mpmath as mp

# The checks below are assert statements: refuse to run when Python strips them (python -O).
if not __debug__:
    raise SystemExit("this program checks by assert; run it without -O")

# High working precision for point approximations; strict outward rounding at dps = 80
mp.mp.dps = 120
mp.iv.dps = 80

# Exact Witness 5 parameters
A_STR = "0.3"
SIG_STR = "1"
K_STR = "0.05"
F_STR = "0.20"
TAU_STR = "0.10"
C_STR = "0.05"
V_LO_STR = "0.18"
V_HI_STR = "0.22"

# Exact 2-pole filtered-mu parameters (also optimal to 15 digits)
B_2P_STR = "2.085892"
C2_2P_STR = "-0.016146"
GAMMA_2P_STR = "0.284547"

# Prior certified bounds
LB_W42_FLOOR = mp.mpf("0.0048386700609468")
UB_W39_CEIL = mp.mpf("0.0113903941123224")
UB_W51_CEIL = mp.mpf("0.0109932730257588")
U_STAR_W51_STR = "0.415721"

A_MP = mp.mpf(A_STR)
SIG_MP = mp.mpf(SIG_STR)
SIG_SQ_MP = SIG_MP ** 2
K_MP = mp.mpf(K_STR)
F_MP = mp.mpf(F_STR)
TAU_MP = mp.mpf(TAU_STR)
C_MP = mp.mpf(C_STR)


def iv_lo(x):
    return mp.mpf(x._mpi_[0]) if hasattr(x, "_mpi_") else mp.mpf(x)


def iv_hi(x):
    return mp.mpf(x._mpi_[1]) if hasattr(x, "_mpi_") else mp.mpf(x)


def iv_wrap(x, eps="1e-75"):
    e = mp.mpf(eps)
    return mp.iv.mpf([x - e, x + e])


def strict_ceil(x_iv, decimals=16):
    xh = iv_hi(x_iv)
    scale = mp.mpf(10) ** decimals
    val = mp.ceil(xh * scale) / scale
    assert val >= xh, f"strict_ceil failed: {val} < {xh}"
    return mp.nstr(val, decimals + 2), val


def strict_floor(x_iv, decimals=16):
    xl = iv_lo(x_iv)
    scale = mp.mpf(10) ** decimals
    val = mp.floor(xl * scale) / scale
    assert val <= xl, f"strict_floor failed: {val} > {xl}"
    return mp.nstr(val, decimals + 2), val


def A_mp(u):
    return SIG_SQ_MP - 2 * A_MP * u


def J_mp(u, T):
    au = A_mp(u)
    return SIG_MP * mp.sqrt(au) - (SIG_SQ_MP * au) / (2 * T * u) - K_MP * T


def certify_w5_roots(v0, T, w):
    """Interval proof that the roots lie in the boxes iv_wrap(.) used below.

    Both functions are strictly monotone on the brackets (J(., T_max) - f increasing on
    [0.15, 0.17], J' decreasing), so a sign change encloses the root.
    """
    iv = mp.iv
    a, k, f = iv.mpf(A_STR), iv.mpf(K_STR), iv.mpf(F_STR)
    lu = lambda u: iv.sqrt(1 - 2 * a * u)
    fee = lambda u: lu(u) * (1 - iv.sqrt(2 * k / u)) - f
    e = mp.mpf("1e-78")
    assert iv_hi(fee(iv.mpf(v0 - e))) < 0 < iv_lo(fee(iv.mpf(v0 + e))), "v0 not enclosed"
    box = iv.mpf([v0 - e, v0 + e])
    T_box = lu(box) / iv.sqrt(2 * k * box)
    T_iv = iv_wrap(T)
    assert iv_lo(T_iv) < iv_lo(T_box) and iv_hi(T_box) < iv_hi(T_iv), "T not enclosed"
    dJ = lambda u: -a / lu(u) + 1 / (2 * T_box * u * u)
    ew = mp.mpf("1e-75")
    assert iv_lo(dJ(iv.mpf(w - ew))) > 0 > iv_hi(dJ(iv.mpf(w + ew))), "w not enclosed"


def solve_w5_mp():
    def fee_res(v):
        au = A_mp(v)
        T = mp.sqrt(SIG_SQ_MP * au / (2 * K_MP * v))
        return J_mp(v, T) - F_MP

    v0 = mp.findroot(fee_res, (mp.mpf("0.15"), mp.mpf("0.17")), solver="anderson")
    T = mp.sqrt(SIG_SQ_MP * A_mp(v0) / (2 * K_MP * v0))

    def J_prime(u):
        au = A_mp(u)
        dA = -2 * A_MP
        return (SIG_MP * dA) / (2 * mp.sqrt(au)) - (SIG_SQ_MP / (2 * T)) * (dA * u - au) / (u ** 2)

    w = mp.findroot(J_prime, (mp.mpf("0.42"), mp.mpf("0.45")), solver="anderson")
    certify_w5_roots(v0, T, w)
    return v0, T, w


def J_iv(u_iv, T_iv):
    iv = mp.iv
    a = iv.mpf(A_STR)
    sig = iv.mpf(SIG_STR)
    sig_sq = sig ** 2
    k = iv.mpf(K_STR)
    au = sig_sq - 2 * a * u_iv
    return sig * iv.sqrt(au) - (sig_sq * au) / (2 * T_iv * u_iv) - k * T_iv


# ---------------------------------------------------------------------------
# Krawczyk-certified 2x2 symmetric CARE solver in mpmath.iv
# ---------------------------------------------------------------------------
def care_res_vec(p, a, sig_sq, gamma, b, c2):
    """
    Symmetric 2x2 CARE residual R(P) = F P + P F^T + G G^T - (1/sig^2) P c c^T P
    for p = [p11, p12, p22], F = [[-a, 0], [gamma, -gamma]], G = [[sig], [0]], c = [b, c2].
    Returns [R11, R12, R22].
    """
    p11, p12, p22 = p
    q1 = b * p11 + c2 * p12  # (Pc)_1
    q2 = b * p12 + c2 * p22  # (Pc)_2
    inv_s2 = 1 / sig_sq
    r11 = -2 * a * p11 + sig_sq - inv_s2 * q1 * q1
    r12 = gamma * p11 - (a + gamma) * p12 - inv_s2 * q1 * q2
    r22 = 2 * gamma * p12 - 2 * gamma * p22 - inv_s2 * q2 * q2
    return [r11, r12, r22]


def care_jac(p, a, sig_sq, gamma, b, c2):
    """Exact 3x3 Jacobian d[R11, R12, R22] / d[p11, p12, p22]."""
    p11, p12, p22 = p
    q1 = b * p11 + c2 * p12
    q2 = b * p12 + c2 * p22
    l1 = q1 / sig_sq
    l2 = q2 / sig_sq
    # Fe = F - L c^T
    fe11 = -a - l1 * b
    fe12 = -l1 * c2
    fe21 = gamma - l2 * b
    fe22 = -gamma - l2 * c2
    # dR = Fe H + H Fe^T
    return [
        [2 * fe11, 2 * fe12, 0 * fe11],
        [fe21, fe11 + fe22, fe12],
        [0 * fe11, 2 * fe21, 2 * fe22],
    ]


def mat3_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mat3_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(3)) for i in range(3)]


def mat3_inv_mp(M):
    A = mp.matrix(M)
    Ai = A ** -1
    return [[Ai[i, j] for j in range(3)] for i in range(3)]


def solve_and_certify_care_2pole_iv(b_str, c2_str, gamma_str):
    """
    Find high-precision point solution p_tilde (dps=120) and rigorously certify
    a unique symmetric PD stabilizing solution P* in X using Krawczyk's theorem
    in strict outward-rounded mpmath.iv (dps=80).
    """
    iv = mp.iv
    b_m, c2_m, g_m = mp.mpf(b_str), mp.mpf(c2_str), mp.mpf(gamma_str)
    # Initial guess from 1D Riccati u and zero cross-coupling
    # -2 a u + 1 - b^2 u^2 = 0
    u0 = (-2 * A_MP + mp.sqrt(4 * A_MP ** 2 + 4 * b_m ** 2 * SIG_SQ_MP)) / (2 * b_m ** 2 / SIG_SQ_MP)
    p = [u0, u0 / 2, u0 / 2]

    # Newton iterations at dps = 120
    for _ in range(30):
        r = care_res_vec(p, A_MP, SIG_SQ_MP, g_m, b_m, c2_m)
        if max(abs(x) for x in r) < mp.mpf("1e-110"):
            break
        J = care_jac(p, A_MP, SIG_SQ_MP, g_m, b_m, c2_m)
        dp = mp.lu_solve(mp.matrix(J), mp.matrix([-x for x in r]))
        p = [p[i] + dp[i] for i in range(3)]

    r_pt = care_res_vec(p, A_MP, SIG_SQ_MP, g_m, b_m, c2_m)
    pt_res_inf = max(abs(x) for x in r_pt)
    assert pt_res_inf < mp.mpf("1e-100"), f"Newton failed to converge: res={pt_res_inf}"

    # Preconditioner Y = J(p_tilde)^{-1}
    Y_mp = mat3_inv_mp(care_jac(p, A_MP, SIG_SQ_MP, g_m, b_m, c2_m))
    Y_iv = [[iv.mpf(Y_mp[i][j]) for j in range(3)] for i in range(3)]
    p_mid_iv = [iv.mpf(p[i]) for i in range(3)]

    a_iv = iv.mpf(A_STR)
    sig_sq_iv = iv.mpf(SIG_STR) ** 2
    g_iv = iv.mpf(gamma_str)
    b_iv = iv.mpf(b_str)
    c2_iv = iv.mpf(c2_str)

    # Krawczyk box X = [p_mid - delta, p_mid + delta]
    delta = mp.mpf("1e-65")
    X = [iv.mpf([iv_lo(p_mid_iv[i]) - delta, iv_hi(p_mid_iv[i]) + delta]) for i in range(3)]
    dx = [X[i] - p_mid_iv[i] for i in range(3)]

    r_mid_iv = care_res_vec(p_mid_iv, a_iv, sig_sq_iv, g_iv, b_iv, c2_iv)
    JX = care_jac(X, a_iv, sig_sq_iv, g_iv, b_iv, c2_iv)
    YJ = mat3_mul(Y_iv, JX)
    I_minus_YJ = [[(iv.mpf(1) if i == j else iv.mpf(0)) - YJ[i][j] for j in range(3)] for i in range(3)]
    contr = mat3_vec(I_minus_YJ, dx)
    Yr = mat3_vec(Y_iv, r_mid_iv)
    K = [p_mid_iv[i] - Yr[i] + contr[i] for i in range(3)]

    # Strict interior inclusion check: K[i] subsetneq int(X[i])
    for i in range(3):
        assert iv_lo(K[i]) > iv_lo(X[i]) and iv_hi(K[i]) < iv_hi(X[i]), (
            f"Krawczyk inclusion failed at index {i}: K={K[i]}, X={X[i]}"
        )

    # Use the strictly tighter certified box K as our enclosure of P*
    p11, p12, p22 = K
    det_p = p11 * p22 - p12 ** 2
    assert iv_lo(p11) > 0 and iv_lo(det_p) > 0, f"P* not strictly PD: p11={p11}, det={det_p}"

    # Residual over K
    res_K = care_res_vec(K, a_iv, sig_sq_iv, g_iv, b_iv, c2_iv)
    for rk in res_K:
        assert iv_lo(rk) <= 0 <= iv_hi(rk), f"CARE residual does not contain 0: {rk}"
    max_res_abs = max(max(abs(iv_lo(rk)), abs(iv_hi(rk))) for rk in res_K)

    # Check Fe Hurwitz stability strictly in mpmath.iv
    l1 = (b_iv * p11 + c2_iv * p12) / sig_sq_iv
    l2 = (b_iv * p12 + c2_iv * p22) / sig_sq_iv
    fe11 = -a_iv - l1 * b_iv
    fe12 = -l1 * c2_iv
    fe21 = g_iv - l2 * b_iv
    fe22 = -g_iv - l2 * c2_iv
    tr_fe = fe11 + fe22
    det_fe = fe11 * fe22 - fe12 * fe21
    assert iv_hi(tr_fe) < 0 and iv_lo(det_fe) > 0, f"Fe not strictly Hurwitz: tr={tr_fe}, det={det_fe}"

    return {
        "p11": p11, "p12": p12, "p22": p22,
        "det_p": det_p,
        "l1": l1, "l2": l2,
        "Fe": ((fe11, fe12), (fe21, fe22)),
        "tr_fe": tr_fe, "det_fe": det_fe,
        "pt_res_inf": pt_res_inf,
        "max_res_K": max_res_abs,
        "max_width_K": max(iv_hi(K[i]) - iv_lo(K[i]) for i in range(3)),
        "p_pt": p,
        "b_iv": b_iv, "c2_iv": c2_iv, "g_iv": g_iv,
    }


def certify_lyap_3x3_iv(fe, rhs_sym):
    """
    Certify the unique symmetric solution M = [m11, m12, m22] of
      Fe^T M + M Fe = rhs_sym   (rhs_sym = [r11, r12, r22])
    using the Krawczyk operator on the 3x3 linear system A m = r in mpmath.iv.
    """
    iv = mp.iv
    (fe11, fe12), (fe21, fe22) = fe
    # (Fe^T M + M Fe)_11 = 2 fe11 m11 + 2 fe21 m12
    # (Fe^T M + M Fe)_12 = fe12 m11 + (fe11 + fe22) m12 + fe21 m22
    # (Fe^T M + M Fe)_22 = 2 fe12 m12 + 2 fe22 m22
    A_iv = [
        [2 * fe11, 2 * fe21, iv.mpf(0)],
        [fe12, fe11 + fe22, fe21],
        [iv.mpf(0), 2 * fe12, 2 * fe22],
    ]
    A_mp = [[(iv_lo(A_iv[i][j]) + iv_hi(A_iv[i][j])) / 2 for j in range(3)] for i in range(3)]
    r_mp = [(iv_lo(rhs_sym[i]) + iv_hi(rhs_sym[i])) / 2 for i in range(3)]
    m_pt = mp.lu_solve(mp.matrix(A_mp), mp.matrix(r_mp))
    m_mid = [iv.mpf(m_pt[i]) for i in range(3)]
    Y_mp = mat3_inv_mp(A_mp)
    Y_iv = [[iv.mpf(Y_mp[i][j]) for j in range(3)] for i in range(3)]

    delta = mp.mpf("1e-60")
    X = [iv.mpf([iv_lo(m_mid[i]) - delta, iv_hi(m_mid[i]) + delta]) for i in range(3)]
    dx = [X[i] - m_mid[i] for i in range(3)]
    res_mid = [sum(A_iv[i][j] * m_mid[j] for j in range(3)) - rhs_sym[i] for i in range(3)]
    YA = mat3_mul(Y_iv, A_iv)
    I_minus_YA = [[(iv.mpf(1) if i == j else iv.mpf(0)) - YA[i][j] for j in range(3)] for i in range(3)]
    K = [m_mid[i] - mat3_vec(Y_iv, res_mid)[i] + mat3_vec(I_minus_YA, dx)[i] for i in range(3)]
    for i in range(3):
        assert iv_lo(K[i]) > iv_lo(X[i]) and iv_hi(K[i]) < iv_hi(X[i]), (
            f"Lyapunov Krawczyk failed at index {i}: K={K[i]}, X={X[i]}"
        )
    return K


def exact_2pole_quantities_iv(care, T_iv, v_str):
    """
    Compute rigorous mpmath.iv enclosures of:
      - J_u, shortfall sf = J(w) - J_u
      - ||k_u||^2 = norm_plus_sq + norm_minus_sq
      - <k_u, k_v> = cross_plus + cross_minus
      - var_cond_u, var_cond_v, var_diff
    for the 2-pole strategy against 1D benchmark v.
    """
    iv = mp.iv
    a = iv.mpf(A_STR)
    sig = iv.mpf(SIG_STR)
    sig_sq = sig ** 2
    k_cost = iv.mpf(K_STR)
    tau = iv.mpf(TAU_STR)
    v_iv = iv.mpf(v_str)

    p11, p12, p22 = care["p11"], care["p12"], care["p22"]
    l1, l2 = care["l1"], care["l2"]
    b, c2, g = care["b_iv"], care["c2_iv"], care["g_iv"]
    fe = care["Fe"]

    # Payoff
    mu_x = b * p11 + c2 * p12
    x_sq = b * b * p11 + 2 * b * c2 * p12 + c2 * c2 * p22
    J_u = mu_x - x_sq / (2 * T_iv) - k_cost * T_iv

    # Past Lyapunov: F^T M_F + M_F F = -E11  (exact closed form, F lower triangular!)
    # -2 a m11 + 2 g m12 = -1
    # -(a + g) m12 + g m22 = 0
    # -2 g m22 = 0  =>  m22 = 0, m12 = 0, m11 = 1/(2a) !!
    # Verify explicitly: F^T [[1/(2a),0],[0,0]] + [[1/(2a),0],[0,0]] F = [[-1,0],[0,0]].
    mF_11 = 1 / (2 * a)
    norm_plus_sq = l1 * l1 * mF_11

    # Future Lyapunov: Fe^T M_Fe + M_Fe Fe = -c c^T  (Krawczyk-certified!)
    rhs_fe = [-(b * b), -(b * c2), -(c2 * c2)]
    mFe11, mFe12, mFe22 = certify_lyap_3x3_iv(fe, rhs_fe)
    # norm_minus_sq = p1^T M_Fe p1 / sig^4, p1 = [p11, p12]
    norm_minus_sq = (p11 * p11 * mFe11 + 2 * p11 * p12 * mFe12 + p12 * p12 * mFe22) / (sig_sq ** 2)
    norm_k_sq = norm_plus_sq + norm_minus_sq

    # 1D benchmark v
    lv = iv.sqrt(sig_sq - 2 * a * v_iv) / sig
    dv = a + lv * (sig_sq * lv / v_iv)
    norm_v_sq = lv * lv * (1 / (2 * a) + 1 / (2 * dv))

    # Cross inner product <k_u, k_v>
    # Past: (aI - F) y+ = L, F = [[-a, 0], [g, -g]] => (2a) y+_1 = l1 => y+_1 = l1 / (2a)
    cross_plus = lv * l1 / (2 * a)

    # Future: (d_v I - Fe^T) y- = c  (exact 2x2 Cramer's rule!)
    (fe11, fe12), (fe21, fe22) = fe
    m11 = dv - fe11
    m12 = -fe21
    m21 = -fe12
    m22 = dv - fe22
    det_m = m11 * m22 - m12 * m21
    assert iv_lo(det_m) > 0, f"det(dv I - Fe^T) not strictly positive: {det_m}"
    ym1 = (m22 * b - m12 * c2) / det_m
    ym2 = (-m21 * b + m11 * c2) / det_m
    cross_minus = (lv / sig_sq) * (p11 * ym1 + p12 * ym2)
    cross = cross_plus + cross_minus

    vm = sig_sq / (2 * a)
    var_u = vm + tau ** 2 - sig_sq * norm_k_sq
    var_v = vm + tau ** 2 - sig_sq * norm_v_sq
    var_diff = sig_sq * (norm_k_sq + norm_v_sq - 2 * cross)
    assert iv_lo(var_u) > 0 and iv_lo(var_v) > 0 and iv_lo(var_diff) > 0

    return {
        "mu_x": mu_x, "x_sq": x_sq, "J_u": J_u,
        "norm_plus_sq": norm_plus_sq, "norm_minus_sq": norm_minus_sq,
        "norm_k_sq": norm_k_sq, "norm_v_sq": norm_v_sq,
        "cross_plus": cross_plus, "cross_minus": cross_minus, "cross": cross,
        "var_u": var_u, "var_v": var_v, "var_diff": var_diff,
    }


def exact_M_from_vars_iv(var_u, var_v, var_diff, N_panels=50000):
    """
    Exact outward-rounded mpmath.iv enclosure of TV(N(0, Sw), N(0, Sv)) in R^2
    where Sw = [[var_u, var_u], [var_u, var_u + var_diff]],
          Sv = [[var_v + var_diff, var_v], [var_v, var_v]],
    using simultaneous diagonalization and an endpoint-safe monotone Riemann sum
    with ZERO truncation error on N_panels panels.
    """
    iv = mp.iv
    u11, u22, u12 = var_u, var_u + var_diff, var_u
    v11, v22, v12 = var_v + var_diff, var_v, var_v
    tr = v11 * u22 + v22 * u11 - 2 * v12 * u12
    det_v = v11 * v22 - v12 ** 2
    det_u = u11 * u22 - u12 ** 2
    s_eig = tr / det_v
    p_eig = det_u / det_v
    disc = iv.sqrt(s_eig ** 2 - 4 * p_eig)
    lam1 = (s_eig + disc) / 2
    lam2 = (s_eig - disc) / 2
    K_thr = iv.log(lam1 * lam2)
    assert iv_lo(lam1) > 1 and iv_hi(lam2) < 1 and iv_lo(K_thr) > 0, (
        f"Eigenvalue sign check failed: lam1={lam1}, lam2={lam2}, K={K_thr}"
    )

    def hyp_tail_iv(a1, a2):
        # f(th) = exp(-K_thr / (2*(a1 cos^2 th - a2 sin^2 th))) is strictly decreasing on [0, th*)
        th_star = iv.atan2(iv.sqrt(a1), iv.sqrt(a2))
        dt_lo = iv.mpf(iv_lo(th_star)) / N_panels
        dt_hi = iv.mpf(iv_hi(th_star)) / N_panels
        # Upper bound on f(0)
        f0 = iv.exp(-K_thr / (2 * a1))
        hi_sum = iv.mpf(iv_hi(f0))
        lo_sum = iv.mpf(0)
        for j in range(1, N_panels):
            # Lower bound: evaluate at j * dt_hi >= j * th*/N (since f is decreasing)
            th_h = j * dt_hi
            dh = 2 * (a1 * iv.cos(th_h) ** 2 - a2 * iv.sin(th_h) ** 2)
            if iv_lo(dh) > 0:
                fl = iv.exp(-K_thr / dh)
                lo_sum += iv.mpf(iv_lo(fl))
            # Upper bound: evaluate at j * dt_lo <= j * th*/N (since f is decreasing)
            th_l = j * dt_lo
            dl = 2 * (a1 * iv.cos(th_l) ** 2 - a2 * iv.sin(th_l) ** 2)
            if iv_lo(dl) > 0:
                fh = iv.exp(-K_thr / dl)
                hi_sum += iv.mpf(iv_hi(fh))
            elif iv_hi(dl) > 0:
                fh = iv.exp(-K_thr / iv.mpf(iv_hi(dl)))
                hi_sum += iv.mpf(iv_hi(fh))
        scale_lo = (2 / iv.pi) * dt_lo
        scale_hi = (2 / iv.pi) * dt_hi
        return iv.mpf([iv_lo(scale_lo * lo_sum), iv_hi(scale_hi * hi_sum)])

    tu = hyp_tail_iv(lam1 - 1, 1 - lam2)
    tv = hyp_tail_iv(1 - 1 / lam1, 1 / lam2 - 1)
    return iv.mpf([iv_lo(tu) - iv_hi(tv), iv_hi(tu) - iv_lo(tv)]), lam1, lam2


def exact_M_1d_iv(u_iv, v_iv, tau_iv, N_panels=50000):
    iv = mp.iv
    a = iv.mpf(A_STR)
    sig = iv.mpf(SIG_STR)
    sig_sq = sig ** 2
    lu = iv.sqrt(sig_sq - 2 * a * u_iv) / sig
    du = a + lu * (sig_sq * lu / u_iv)
    lv = iv.sqrt(sig_sq - 2 * a * v_iv) / sig
    dv = a + lv * (sig_sq * lv / v_iv)
    nu = lu * lu * (1 / (2 * a) + 1 / (2 * du))
    nv = lv * lv * (1 / (2 * a) + 1 / (2 * dv))
    cr = lu * lv * (1 / (2 * a) + 1 / (du + dv))
    vm = sig_sq / (2 * a)
    var_u = vm + tau_iv ** 2 - sig_sq * nu
    var_v = vm + tau_iv ** 2 - sig_sq * nv
    var_diff = sig_sq * (nu + nv - 2 * cr)
    return exact_M_from_vars_iv(var_u, var_v, var_diff, N_panels=N_panels)


def quad_crosscheck_2pole(p_pt, b_str, c2_str, gamma_str, v_str):
    """Independent mpmath.quad (dps=40) check of ||k_u||^2 and <k_u, k_v>."""
    with mp.workdps(40):
        a = mp.mpf(A_STR)
        s2 = mp.mpf(SIG_STR) ** 2
        g = mp.mpf(gamma_str)
        b = mp.mpf(b_str)
        c2 = mp.mpf(c2_str)
        v = mp.mpf(v_str)
        p11, p12, p22 = [mp.mpf(x) for x in p_pt]
        F = mp.matrix([[-a, 0], [g, -g]])
        c = mp.matrix([[b], [c2]])
        P = mp.matrix([[p11, p12], [p12, p22]])
        L = P * c / s2
        Fe = F - L * c.T
        p1 = mp.matrix([[p11], [p12]])
        lv = mp.sqrt(s2 - 2 * a * v)
        dv = a + lv * lv / v

        def kp(t):
            return (mp.expm(F * t) * L)[0, 0]

        def km(r):
            return (p1.T * mp.expm(Fe.T * r) * c)[0, 0] / s2

        np_sq = mp.quad(lambda t: kp(t) ** 2, [0, 30, 100, mp.inf])
        nm_sq = mp.quad(lambda r: km(r) ** 2, [0, 10, 40, mp.inf])
        cp = mp.quad(lambda t: kp(t) * lv * mp.exp(-a * t), [0, 30, 100, mp.inf])
        cm = mp.quad(lambda r: km(r) * lv * mp.exp(-dv * r), [0, 10, 40, mp.inf])
        return np_sq + nm_sq, cp + cm


def main():
    t0 = time.time()
    print("=" * 86)
    print("STRICT OUTWARD-ROUNDED mpmath.iv CERTIFICATION OF 2-POLE FILTERED-MU UB")
    print("Witness 5: C = 0.05, I = [0.18, 0.22], tau = 0.10, a = 0.3, Sigma = 1, k = 0.05")
    print("Working precision: mpmath.mp.dps = 120 | Outward-rounded interval: mpmath.iv.dps = 80")
    print("=" * 86)

    v0, T_comm, w = solve_w5_mp()
    Jw = J_mp(w, T_comm)
    T_iv = iv_wrap(T_comm)
    w_iv = iv_wrap(w)
    C_iv = mp.iv.mpf(C_STR)
    Jw_iv = J_iv(w_iv, T_iv)

    print("\n--- 0. Witness 5 Primitives (dps=120 / iv dps=80) ---")
    print(f"v0      = {mp.nstr(v0, 22)}")
    print(f"T       = {mp.nstr(T_comm, 22)}")
    print(f"w       = {mp.nstr(w, 22)}")
    print(f"J(w)    = {mp.nstr(Jw, 22)}")

    # ------------------------------------------------------------------
    # 1. Krawczyk-certified CARE solution for the 2-pole parameters
    # ------------------------------------------------------------------
    print("\n--- 1. Krawczyk-Certified 2x2 CARE Solution (mpmath.iv, dps=80) ---")
    print(f"Parameters: b = {B_2P_STR}, c2 = {C2_2P_STR}, gamma = {GAMMA_2P_STR}")
    care = solve_and_certify_care_2pole_iv(B_2P_STR, C2_2P_STR, GAMMA_2P_STR)
    print(f"Point Newton residual ||R(p_tilde)||_inf = {mp.nstr(care['pt_res_inf'], 6)}")
    print(f"Krawczyk theorem PASSED: K(X) subsetneq int(X) strictly for all 3 components!")
    print(f"  P11   = [{mp.nstr(iv_lo(care['p11']), 20)}, {mp.nstr(iv_hi(care['p11']), 20)}]")
    print(f"  P12   = [{mp.nstr(iv_lo(care['p12']), 20)}, {mp.nstr(iv_hi(care['p12']), 20)}]")
    print(f"  P22   = [{mp.nstr(iv_lo(care['p22']), 20)}, {mp.nstr(iv_hi(care['p22']), 20)}]")
    print(f"  det(P)= [{mp.nstr(iv_lo(care['det_p']), 16)}, {mp.nstr(iv_hi(care['det_p']), 16)}] > 0 (PD)")
    print(f"  L     = ({mp.nstr(iv_lo(care['l1']), 14)}, {mp.nstr(iv_lo(care['l2']), 14)})")
    print(f"  tr(Fe)= {mp.nstr(iv_hi(care['tr_fe']), 14)} < 0,  det(Fe) = {mp.nstr(iv_lo(care['det_fe']), 14)} > 0 (Hurwitz)")
    print(f"  Max CARE box width = {mp.nstr(care['max_width_K'], 6)},  max |R(K)| = {mp.nstr(care['max_res_K'], 6)} (0 in R(K) verified)")

    # ------------------------------------------------------------------
    # 2. Certified Lyapunov enclosures & independent mpmath.quad check
    # ------------------------------------------------------------------
    print("\n--- 2. Certified Smoother Kernel Norms & Payoff (v = 0.22) ---")
    q22 = exact_2pole_quantities_iv(care, T_iv, V_HI_STR)
    sf_2p = Jw_iv - q22["J_u"]
    print(f"mu_x = E[mu x]   = [{mp.nstr(iv_lo(q22['mu_x']), 18)}, {mp.nstr(iv_hi(q22['mu_x']), 18)}]")
    print(f"x_sq = E[x^2]    = [{mp.nstr(iv_lo(q22['x_sq']), 18)}, {mp.nstr(iv_hi(q22['x_sq']), 18)}]")
    print(f"J(2-pole)        = [{mp.nstr(iv_lo(q22['J_u']), 18)}, {mp.nstr(iv_hi(q22['J_u']), 18)}]")
    print(f"sf = J(w)-J(2p)  = [{mp.nstr(iv_lo(sf_2p), 18)}, {mp.nstr(iv_hi(sf_2p), 18)}]")
    print(f"||k_u||^2        = [{mp.nstr(iv_lo(q22['norm_k_sq']), 18)}, {mp.nstr(iv_hi(q22['norm_k_sq']), 18)}]")
    print(f"<k_u, k_0.22>    = [{mp.nstr(iv_lo(q22['cross']), 18)}, {mp.nstr(iv_hi(q22['cross']), 18)}]")
    print(f"var_cond(2-pole) = [{mp.nstr(iv_lo(q22['var_u']), 18)}, {mp.nstr(iv_hi(q22['var_u']), 18)}]")
    print(f"var_cond(0.22)   = [{mp.nstr(iv_lo(q22['var_v']), 18)}, {mp.nstr(iv_hi(q22['var_v']), 18)}]")
    print(f"var_diff         = [{mp.nstr(iv_lo(q22['var_diff']), 18)}, {mp.nstr(iv_hi(q22['var_diff']), 18)}]")

    nq_quad, cr_quad = quad_crosscheck_2pole(care["p_pt"], B_2P_STR, C2_2P_STR, GAMMA_2P_STR, V_HI_STR)
    err_nk = abs(nq_quad - (iv_lo(q22["norm_k_sq"]) + iv_hi(q22["norm_k_sq"])) / 2)
    err_cr = abs(cr_quad - (iv_lo(q22["cross"]) + iv_hi(q22["cross"])) / 2)
    print(f"Independent mpmath.quad (dps=40) check:")
    print(f"  |||k_u||^2_quad - ||k_u||^2_Lyap|     = {mp.nstr(err_nk, 6)}")
    print(f"  |<k_u,k_v>_quad - <k_u,k_v>_Sylv|     = {mp.nstr(err_cr, 6)}")
    assert err_nk < mp.mpf("1e-25") and err_cr < mp.mpf("1e-25"), "quad cross-check mismatch!"

    # ------------------------------------------------------------------
    # 3. Strict outward-rounded M(2-pole, 0.22) — 50,000 and 200,000 panels
    # ------------------------------------------------------------------
    print("\n--- 3. Strict Outward-Rounded M(2-pole, 0.22) Enclosure ---")
    for npan in (50000, 200000):
        tp = time.time()
        M_2p, l1_2p, l2_2p = exact_M_from_vars_iv(q22["var_u"], q22["var_v"], q22["var_diff"], N_panels=npan)
        UB_2p = sf_2p + C_iv * M_2p
        ceil16_s, ceil16 = strict_ceil(UB_2p, 16)
        ceil12_s, _ = strict_ceil(UB_2p, 12)
        wM = iv_hi(M_2p) - iv_lo(M_2p)
        print(f"N_panels = {npan:6d} ({time.time() - tp:5.1f}s):")
        print(f"  Rel eigs: lam1 = {mp.nstr(iv_lo(l1_2p), 12)}, lam2 = {mp.nstr(iv_lo(l2_2p), 12)}")
        print(f"  M(2p, 0.22)       = [{mp.nstr(iv_lo(M_2p), 18)}, {mp.nstr(iv_hi(M_2p), 18)}]  (width={mp.nstr(wM, 5)})")
        print(f"  0.05 * M(2p,0.22) = [{mp.nstr(iv_lo(C_iv*M_2p), 18)}, {mp.nstr(iv_hi(C_iv*M_2p), 18)}]")
        print(f"  UB(2p, 0.22)      = [{mp.nstr(iv_lo(UB_2p), 18)}, {mp.nstr(iv_hi(UB_2p), 18)}]")
        print(f"  STRICT CEIL (16d) = {ceil16_s}   (vs 1D u*: {mp.nstr(UB_W51_CEIL, 16)}, diff = {mp.nstr(ceil16 - UB_W51_CEIL, 8)})")
        print(f"  STRICT CEIL (12d) = {ceil12_s}")
        assert iv_hi(UB_2p) < UB_W51_CEIL, f"2-pole UB {iv_hi(UB_2p)} not strictly below the 1D u* bound {UB_W51_CEIL}!"
        final_UB_2p = UB_2p
        final_ceil16_s, final_ceil16 = ceil16_s, ceil16

    # Also verify other endpoint v = 0.18 is strictly larger (so v = 0.22 is the tight infimum witness)
    q18 = exact_2pole_quantities_iv(care, T_iv, V_LO_STR)
    M_18, _, _ = exact_M_from_vars_iv(q18["var_u"], q18["var_v"], q18["var_diff"], N_panels=5000)
    UB_18 = sf_2p + C_iv * M_18
    print(f"\nEndpoint check v = 0.18 (5,000 panels):")
    print(f"  UB(2p, 0.18)      = [{mp.nstr(iv_lo(UB_18), 10)}, {mp.nstr(iv_hi(UB_18), 10)}]  (>> UB(2p, 0.22))")
    assert iv_lo(UB_18) > iv_hi(final_UB_2p)

    # ------------------------------------------------------------------
    # 4. Baseline check: reproduce the 1D u* bound with same tightened Riemann sum
    # ------------------------------------------------------------------
    print("\n--- 4. Baseline Cross-Check: 1D u* = 0.415721 (50,000 panels) ---")
    u_star_iv = mp.iv.mpf(U_STAR_W51_STR)
    sf_w51 = Jw_iv - J_iv(u_star_iv, T_iv)
    M_w51, _, _ = exact_M_1d_iv(u_star_iv, mp.iv.mpf(V_HI_STR), mp.iv.mpf(TAU_STR), N_panels=50000)
    UB_w51_chk = sf_w51 + C_iv * M_w51
    w51_s, _ = strict_ceil(UB_w51_chk, 16)
    print(f"  UB(1D u*, 0.22)   = [{mp.nstr(iv_lo(UB_w51_chk), 18)}, {mp.nstr(iv_hi(UB_w51_chk), 18)}]")
    print(f"  STRICT CEIL (16d) = {w51_s}   (reference value: {mp.nstr(UB_W51_CEIL, 16)})")

    # ------------------------------------------------------------------
    # 5. Summary table & updated Witness 5 bracket
    # ------------------------------------------------------------------
    print("\n" + "=" * 86)
    print("FINAL CERTIFIED WITNESS 5 BRACKET (STRICT OUTWARD-ROUNDED mpmath.iv, dps = 80)")
    print("=" * 86)
    ratio_w39 = UB_W39_CEIL / LB_W42_FLOOR
    ratio_w51 = UB_W51_CEIL / LB_W42_FLOOR
    ratio_w53 = final_ceil16 / LB_W42_FLOOR
    width_w51 = UB_W51_CEIL - LB_W42_FLOOR
    width_w53 = final_ceil16 - LB_W42_FLOOR
    print(f"Pure x^w:               UB <= {mp.nstr(UB_W39_CEIL, 16)}  (ratio = {mp.nstr(ratio_w39, 8)}x)")
    print(f"1D x^u*:                UB <= {mp.nstr(UB_W51_CEIL, 16)}  (ratio = {mp.nstr(ratio_w51, 8)}x)")
    print(f"2-pole OU:              UB <= {final_ceil16_s}  (ratio = {mp.nstr(ratio_w53, 8)}x)")
    print(f"Gain vs 1D u* (ceil): -{mp.nstr(UB_W51_CEIL - final_ceil16, 10)}  (-{mp.nstr((1 - final_ceil16/UB_W51_CEIL)*100, 6)}%)")
    print(f"Gain vs x^w (ceil): -{mp.nstr(UB_W39_CEIL - final_ceil16, 10)}  (-{mp.nstr((1 - final_ceil16/UB_W39_CEIL)*100, 6)}%)")
    print(f"Width (LB to UB):        {mp.nstr(width_w53, 12)}  (vs 1D u*: {mp.nstr(width_w51, 12)})")
    print(f"LB share of UB:         {mp.nstr(LB_W42_FLOOR / final_ceil16 * 100, 7)}%")
    print(f"Elapsed wall time:      {time.time() - t0:.1f}s")
    print("\nALL ASSERTIONS PASSED (exit 0).")


if __name__ == "__main__":
    main()
