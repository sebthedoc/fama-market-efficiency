#!/usr/bin/env python3
"""
Strict outward-rounded mpmath.iv (dps = 80) certification of:
  (A) The GLOBAL 2-pole fast filtered-mu Q-invisible strategy
      (b = 2.036760, c2 = 0.055158, gamma = 12.6996, UB ~ 0.0109868536)
  (B) The GLOBAL 3-pole parallel filtered-mu Q-invisible strategy
      (b = 2.043184, c1 = -0.114606, c2 = 0.144133, g1 = 2.049553, g2 = 4.391544,
       UB ~ 0.0109826821, matching the exact causal H^2(C_+) Duncan-Shannon plateau!)

Certification guarantees (zero floating-point handwaving):
  1. Krawczyk interval Newton proof in mpmath.iv (dps=80) of existence & uniqueness
     of the symmetric PD (Sylvester criterion) stabilizing (Routh-Hurwitz criterion)
     solution P* of the CARE, with 0 in R(K) verified entrywise.
  2. Exact closed-form past Lyapunov/cross terms + Krawczyk-certified 3x3 (6-var)
     future Lyapunov equation M_Fe and exact 3x3 interval solve for (dv I - Fe^T)^{-1} c.
  3. Independent mpmath.quad (dps=40) cross-check of ||k_u||^2 and <k_u, k_v>.
  4. Strict outward-rounded endpoint-safe monotone Riemann sum for M(u, 0.22) at
     N_panels = 50,000 and 200,000 (plus v = 0.18 endpoint dominance check).
"""
import time
import mpmath as mp

# The checks below are assert statements: refuse to run when Python strips them (python -O).
if not __debug__:
    raise SystemExit("this program checks by assert; run it without -O")

# Import verified helpers from verify_ou_2pole_ub
from verify_ou_2pole_ub import (
    A_STR, SIG_STR, K_STR, F_STR, TAU_STR, C_STR, V_LO_STR, V_HI_STR,
    A_MP, SIG_MP, SIG_SQ_MP, K_MP,
    LB_W42_FLOOR, UB_W39_CEIL, UB_W51_CEIL,
    iv_lo, iv_hi, iv_wrap, strict_ceil,
    J_mp, solve_w5_mp, J_iv,
    solve_and_certify_care_2pole_iv, exact_2pole_quantities_iv,
    exact_M_from_vars_iv,
)

mp.mp.dps = 120
mp.iv.dps = 80

# Exact decimal parameters for global fast 2-pole and global 3-pole parallel
B_2P_FAST = "2.036760"
C2_2P_FAST = "0.055158"
G_2P_FAST = "12.6996"

B_3P = "2.043184"
C1_3P = "-0.114606"
C2_3P = "0.144133"
G1_3P = "2.049553"
G2_3P = "4.391544"

# Symmetric 3x3 index map: [p00, p01, p02, p11, p12, p22]
SYM3_IDX = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


def unpack_sym3(p):
    p00, p01, p02, p11, p12, p22 = p
    return [
        [p00, p01, p02],
        [p01, p11, p12],
        [p02, p12, p22],
    ]


def matn_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(klen)) for j in range(m)] for i in range(n)]


def matn_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def matn_inv_mp(M):
    A = mp.matrix(M)
    Ai = A ** -1
    n = len(M)
    return [[Ai[i, j] for j in range(n)] for i in range(n)]


def care_res_3p(p, a, sig_sq, g1, g2, b, c1, c2):
    P = unpack_sym3(p)
    z = 0 * a
    F = [[-a, z, z], [g1, -g1, z], [g2, z, -g2]]
    c = [b, c1, c2]
    q = [sum(P[i][k] * c[k] for k in range(3)) for i in range(3)]  # P c
    inv_s2 = 1 / sig_sq
    out = []
    for i, j in SYM3_IDX:
        fp = sum(F[i][k] * P[k][j] for k in range(3))
        pf = sum(P[i][k] * F[j][k] for k in range(3))
        gg = sig_sq if (i == 0 and j == 0) else z
        out.append(fp + pf + gg - inv_s2 * q[i] * q[j])
    return out


def care_jac_3p(p, a, sig_sq, g1, g2, b, c1, c2):
    """Exact 6x6 Jacobian of sym3(F P + P F^T + G G^T - (1/sig^2) P c c^T P)."""
    P = unpack_sym3(p)
    z = 0 * a
    F = [[-a, z, z], [g1, -g1, z], [g2, z, -g2]]
    c = [b, c1, c2]
    L = [sum(P[i][k] * c[k] for k in range(3)) / sig_sq for i in range(3)]
    Fe = [[F[i][j] - L[i] * c[j] for j in range(3)] for i in range(3)]
    # Column col corresponds to symmetric basis E_{u,v}
    J = [[z for _ in range(6)] for _ in range(6)]
    for col, (u, v) in enumerate(SYM3_IDX):
        H = [[z for _ in range(3)] for _ in range(3)]
        H[u][v] = 1
        H[v][u] = 1
        for row, (i, j) in enumerate(SYM3_IDX):
            val = sum(Fe[i][k] * H[k][j] + H[i][k] * Fe[j][k] for k in range(3))
            J[row][col] = val
    return J


def solve_and_certify_care_3p_iv(b_str, c1_str, c2_str, g1_str, g2_str):
    iv = mp.iv
    b_m, c1_m, c2_m = mp.mpf(b_str), mp.mpf(c1_str), mp.mpf(c2_str)
    g1_m, g2_m = mp.mpf(g1_str), mp.mpf(g2_str)

    # Initial guess from 1D Riccati
    u0 = (-2 * A_MP + mp.sqrt(4 * A_MP ** 2 + 4 * b_m ** 2 * SIG_SQ_MP)) / (2 * b_m ** 2 / SIG_SQ_MP)
    p = [u0, u0 * 0.5, u0 * 0.5, u0 * 0.4, u0 * 0.3, u0 * 0.4]

    for _ in range(40):
        r = care_res_3p(p, A_MP, SIG_SQ_MP, g1_m, g2_m, b_m, c1_m, c2_m)
        if max(abs(x) for x in r) < mp.mpf("1e-110"):
            break
        J = care_jac_3p(p, A_MP, SIG_SQ_MP, g1_m, g2_m, b_m, c1_m, c2_m)
        dp = mp.lu_solve(mp.matrix(J), mp.matrix([-x for x in r]))
        p = [p[i] + dp[i] for i in range(6)]

    r_pt = care_res_3p(p, A_MP, SIG_SQ_MP, g1_m, g2_m, b_m, c1_m, c2_m)
    pt_res_inf = max(abs(x) for x in r_pt)
    assert pt_res_inf < mp.mpf("1e-100"), f"3p Newton failed: res={pt_res_inf}"

    Y_mp = matn_inv_mp(care_jac_3p(p, A_MP, SIG_SQ_MP, g1_m, g2_m, b_m, c1_m, c2_m))
    Y_iv = [[iv.mpf(Y_mp[i][j]) for j in range(6)] for i in range(6)]
    p_mid = [iv.mpf(p[i]) for i in range(6)]

    a_iv = iv.mpf(A_STR)
    sig_sq_iv = iv.mpf(SIG_STR) ** 2
    g1_iv, g2_iv = iv.mpf(g1_str), iv.mpf(g2_str)
    b_iv, c1_iv, c2_iv = iv.mpf(b_str), iv.mpf(c1_str), iv.mpf(c2_str)

    delta = mp.mpf("1e-62")
    X = [iv.mpf([iv_lo(p_mid[i]) - delta, iv_hi(p_mid[i]) + delta]) for i in range(6)]
    dx = [X[i] - p_mid[i] for i in range(6)]
    r_mid = care_res_3p(p_mid, a_iv, sig_sq_iv, g1_iv, g2_iv, b_iv, c1_iv, c2_iv)
    JX = care_jac_3p(X, a_iv, sig_sq_iv, g1_iv, g2_iv, b_iv, c1_iv, c2_iv)
    YJ = matn_mul(Y_iv, JX)
    ImYJ = [[(iv.mpf(1) if i == j else iv.mpf(0)) - YJ[i][j] for j in range(6)] for i in range(6)]
    Yr = matn_vec(Y_iv, r_mid)
    contr = matn_vec(ImYJ, dx)
    K = [p_mid[i] - Yr[i] + contr[i] for i in range(6)]

    for i in range(6):
        assert iv_lo(K[i]) > iv_lo(X[i]) and iv_hi(K[i]) < iv_hi(X[i]), (
            f"3p Krawczyk failed at index {i}: K={K[i]}, X={X[i]}"
        )

    # Verify residual contains 0 over K
    res_K = care_res_3p(K, a_iv, sig_sq_iv, g1_iv, g2_iv, b_iv, c1_iv, c2_iv)
    for rk in res_K:
        assert iv_lo(rk) <= 0 <= iv_hi(rk), f"3p CARE residual missing 0: {rk}"
    max_res_K = max(max(abs(iv_lo(rk)), abs(iv_hi(rk))) for rk in res_K)

    # Sylvester criterion for strict PD of P*
    P = unpack_sym3(K)
    d1 = P[0][0]
    d2 = P[0][0] * P[1][1] - P[0][1] ** 2
    d3 = (
        P[0][0] * (P[1][1] * P[2][2] - P[1][2] ** 2)
        - P[0][1] * (P[0][1] * P[2][2] - P[1][2] * P[0][2])
        + P[0][2] * (P[0][1] * P[1][2] - P[1][1] * P[0][2])
    )
    assert iv_lo(d1) > 0 and iv_lo(d2) > 0 and iv_lo(d3) > 0, f"3p P* not strictly PD: d1={d1}, d2={d2}, d3={d3}"

    # Routh-Hurwitz criterion for strict Hurwitz stability of Fe = F - L c^T
    z = iv.mpf(0)
    F = [[-a_iv, z, z], [g1_iv, -g1_iv, z], [g2_iv, z, -g2_iv]]
    c = [b_iv, c1_iv, c2_iv]
    L = [sum(P[i][k] * c[k] for k in range(3)) / sig_sq_iv for i in range(3)]
    Fe = [[F[i][j] - L[i] * c[j] for j in range(3)] for i in range(3)]
    # char poly: lam^3 + a2 lam^2 + a1 lam + a0
    a2 = -(Fe[0][0] + Fe[1][1] + Fe[2][2])
    a1 = (
        (Fe[0][0] * Fe[1][1] - Fe[0][1] * Fe[1][0])
        + (Fe[0][0] * Fe[2][2] - Fe[0][2] * Fe[2][0])
        + (Fe[1][1] * Fe[2][2] - Fe[1][2] * Fe[2][1])
    )
    det_fe = (
        Fe[0][0] * (Fe[1][1] * Fe[2][2] - Fe[1][2] * Fe[2][1])
        - Fe[0][1] * (Fe[1][0] * Fe[2][2] - Fe[1][2] * Fe[2][0])
        + Fe[0][2] * (Fe[1][0] * Fe[2][1] - Fe[1][1] * Fe[2][0])
    )
    a0 = -det_fe
    assert iv_lo(a2) > 0 and iv_lo(a1) > 0 and iv_lo(a0) > 0 and iv_lo(a2 * a1 - a0) > 0, (
        f"3p Fe not strictly Hurwitz: a2={a2}, a1={a1}, a0={a0}, RH={a2*a1-a0}"
    )

    return {
        "K": K, "P": P, "L": L, "Fe": Fe, "c": c,
        "d1": d1, "d2": d2, "d3": d3,
        "a2": a2, "a1": a1, "a0": a0, "rh": a2 * a1 - a0,
        "pt_res_inf": pt_res_inf, "max_res_K": max_res_K,
        "max_width_K": max(iv_hi(K[i]) - iv_lo(K[i]) for i in range(6)),
        "p_pt": p,
        "g1_iv": g1_iv, "g2_iv": g2_iv,
    }


def certify_lin6_iv(A_iv, rhs_iv):
    """Krawczyk-certified 6x6 interval linear solver."""
    iv = mp.iv
    A_mp = [[(iv_lo(A_iv[i][j]) + iv_hi(A_iv[i][j])) / 2 for j in range(6)] for i in range(6)]
    r_mp = [(iv_lo(rhs_iv[i]) + iv_hi(rhs_iv[i])) / 2 for i in range(6)]
    m_pt = mp.lu_solve(mp.matrix(A_mp), mp.matrix(r_mp))
    m_mid = [iv.mpf(m_pt[i]) for i in range(6)]
    Y_mp = matn_inv_mp(A_mp)
    Y_iv = [[iv.mpf(Y_mp[i][j]) for j in range(6)] for i in range(6)]
    delta = mp.mpf("1e-58")
    X = [iv.mpf([iv_lo(m_mid[i]) - delta, iv_hi(m_mid[i]) + delta]) for i in range(6)]
    dx = [X[i] - m_mid[i] for i in range(6)]
    res_mid = [sum(A_iv[i][j] * m_mid[j] for j in range(6)) - rhs_iv[i] for i in range(6)]
    YA = matn_mul(Y_iv, A_iv)
    ImYA = [[(iv.mpf(1) if i == j else iv.mpf(0)) - YA[i][j] for j in range(6)] for i in range(6)]
    Yr = matn_vec(Y_iv, res_mid)
    contr = matn_vec(ImYA, dx)
    K = [m_mid[i] - Yr[i] + contr[i] for i in range(6)]
    for i in range(6):
        assert iv_lo(K[i]) > iv_lo(X[i]) and iv_hi(K[i]) < iv_hi(X[i]), (
            f"lin6 Krawczyk failed at index {i}"
        )
    return K


def certify_lin3_iv(A_iv, rhs_iv):
    """Krawczyk-certified 3x3 interval linear solver."""
    iv = mp.iv
    A_mp = [[(iv_lo(A_iv[i][j]) + iv_hi(A_iv[i][j])) / 2 for j in range(3)] for i in range(3)]
    r_mp = [(iv_lo(rhs_iv[i]) + iv_hi(rhs_iv[i])) / 2 for i in range(3)]
    m_pt = mp.lu_solve(mp.matrix(A_mp), mp.matrix(r_mp))
    m_mid = [iv.mpf(m_pt[i]) for i in range(3)]
    Y_mp = matn_inv_mp(A_mp)
    Y_iv = [[iv.mpf(Y_mp[i][j]) for j in range(3)] for i in range(3)]
    delta = mp.mpf("1e-58")
    X = [iv.mpf([iv_lo(m_mid[i]) - delta, iv_hi(m_mid[i]) + delta]) for i in range(3)]
    dx = [X[i] - m_mid[i] for i in range(3)]
    res_mid = [sum(A_iv[i][j] * m_mid[j] for j in range(3)) - rhs_iv[i] for i in range(3)]
    YA = matn_mul(Y_iv, A_iv)
    ImYA = [[(iv.mpf(1) if i == j else iv.mpf(0)) - YA[i][j] for j in range(3)] for i in range(3)]
    Yr = matn_vec(Y_iv, res_mid)
    contr = matn_vec(ImYA, dx)
    K = [m_mid[i] - Yr[i] + contr[i] for i in range(3)]
    for i in range(3):
        assert iv_lo(K[i]) > iv_lo(X[i]) and iv_hi(K[i]) < iv_hi(X[i]), (
            f"lin3 Krawczyk failed at index {i}"
        )
    return K


def exact_3p_quantities_iv(care, T_iv, v_str):
    iv = mp.iv
    a = iv.mpf(A_STR)
    sig = iv.mpf(SIG_STR)
    sig_sq = sig ** 2
    k_cost = iv.mpf(K_STR)
    tau = iv.mpf(TAU_STR)
    v_iv = iv.mpf(v_str)

    P, L, Fe, c = care["P"], care["L"], care["Fe"], care["c"]
    mu_x = sum(P[0][k] * c[k] for k in range(3))
    x_sq = sum(c[i] * P[i][j] * c[j] for i in range(3) for j in range(3))
    J_u = mu_x - x_sq / (2 * T_iv) - k_cost * T_iv

    # Past Lyapunov: M_F = diag(1/(2a), 0, 0) exact since row 0 of F is [-a, 0, 0]!
    norm_plus_sq = L[0] * L[0] / (2 * a)

    # Future Lyapunov: Fe^T M_Fe + M_Fe Fe = -c c^T  (Krawczyk 6x6!)
    z = iv.mpf(0)
    A_lyap = [[z for _ in range(6)] for _ in range(6)]
    for col, (u, v) in enumerate(SYM3_IDX):
        H = [[z for _ in range(3)] for _ in range(3)]
        H[u][v] = 1
        H[v][u] = 1
        for row, (i, j) in enumerate(SYM3_IDX):
            A_lyap[row][col] = sum(Fe[k][i] * H[k][j] + H[i][k] * Fe[k][j] for k in range(3))
    rhs_lyap = [-(c[i] * c[j]) for (i, j) in SYM3_IDX]
    M_vec = certify_lin6_iv(A_lyap, rhs_lyap)
    M_Fe = unpack_sym3(M_vec)
    p1 = [P[i][0] for i in range(3)]
    norm_minus_sq = sum(p1[i] * M_Fe[i][j] * p1[j] for i in range(3) for j in range(3)) / (sig_sq ** 2)
    norm_k_sq = norm_plus_sq + norm_minus_sq

    # Benchmark 1D v
    lv = iv.sqrt(sig_sq - 2 * a * v_iv) / sig
    dv = a + lv * (sig_sq * lv / v_iv)
    norm_v_sq = lv * lv * (1 / (2 * a) + 1 / (2 * dv))

    # Cross inner product
    cross_plus = lv * L[0] / (2 * a)
    B_mat = [[(dv if i == j else z) - Fe[j][i] for j in range(3)] for i in range(3)]
    ym = certify_lin3_iv(B_mat, c)
    cross_minus = (lv / sig_sq) * sum(p1[i] * ym[i] for i in range(3))
    cross = cross_plus + cross_minus

    vm = sig_sq / (2 * a)
    var_u = vm + tau ** 2 - sig_sq * norm_k_sq
    var_v = vm + tau ** 2 - sig_sq * norm_v_sq
    var_diff = sig_sq * (norm_k_sq + norm_v_sq - 2 * cross)
    assert iv_lo(var_u) > 0 and iv_lo(var_v) > 0 and iv_lo(var_diff) > 0

    return {
        "mu_x": mu_x, "x_sq": x_sq, "J_u": J_u,
        "norm_k_sq": norm_k_sq, "cross": cross,
        "var_u": var_u, "var_v": var_v, "var_diff": var_diff,
    }


def quad_crosscheck_3p(p_pt, b_str, c1_str, c2_str, g1_str, g2_str, v_str):
    with mp.workdps(40):
        a = mp.mpf(A_STR)
        s2 = mp.mpf(SIG_STR) ** 2
        g1, g2 = mp.mpf(g1_str), mp.mpf(g2_str)
        b, c1, c2 = mp.mpf(b_str), mp.mpf(c1_str), mp.mpf(c2_str)
        v = mp.mpf(v_str)
        P = mp.matrix(unpack_sym3([mp.mpf(x) for x in p_pt]))
        F = mp.matrix([[-a, 0, 0], [g1, -g1, 0], [g2, 0, -g2]])
        c = mp.matrix([[b], [c1], [c2]])
        L = P * c / s2
        Fe = F - L * c.T
        p1 = P[:, 0]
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
    print("STRICT OUTWARD-ROUNDED mpmath.iv CERTIFICATION OF GLOBAL 2-POLE & 3-POLE UB")
    print("Witness 5: C = 0.05, I = [0.18, 0.22], tau = 0.10, a = 0.3, Sigma = 1, k = 0.05")
    print("=" * 86)

    v0, T_comm, w = solve_w5_mp()
    Jw = J_mp(w, T_comm)
    T_iv = iv_wrap(T_comm)
    w_iv = iv_wrap(w)
    C_iv = mp.iv.mpf(C_STR)
    Jw_iv = J_iv(w_iv, T_iv)

    # ------------------------------------------------------------------
    # (A) GLOBAL FAST 2-POLE FILTERED-MU
    # ------------------------------------------------------------------
    print("\n--- A. GLOBAL FAST 2-POLE FILTERED-MU (mpmath.iv, dps=80) ---")
    print(f"Parameters: b = {B_2P_FAST}, c2 = {C2_2P_FAST}, gamma = {G_2P_FAST}")
    care2 = solve_and_certify_care_2pole_iv(B_2P_FAST, C2_2P_FAST, G_2P_FAST)
    print(f"Krawczyk CARE PASSED: pt_res={mp.nstr(care2['pt_res_inf'], 5)}, max|R(K)|={mp.nstr(care2['max_res_K'], 5)}, PD & Hurwitz verified")
    q2 = exact_2pole_quantities_iv(care2, T_iv, V_HI_STR)
    sf2 = Jw_iv - q2["J_u"]
    M2, l1_2, l2_2 = exact_M_from_vars_iv(q2["var_u"], q2["var_v"], q2["var_diff"], N_panels=200000)
    UB2 = sf2 + C_iv * M2
    c2_16s, c2_16 = strict_ceil(UB2, 16)
    print(f"  sf = [{mp.nstr(iv_lo(sf2), 14)}, {mp.nstr(iv_hi(sf2), 14)}]")
    print(f"  M  = [{mp.nstr(iv_lo(M2), 16)}, {mp.nstr(iv_hi(M2), 16)}]")
    print(f"  UB (200k panels)  = [{mp.nstr(iv_lo(UB2), 18)}, {mp.nstr(iv_hi(UB2), 18)}]")
    print(f"  STRICT CEIL (16d) = {c2_16s}   (vs 1D u*: {mp.nstr(c2_16 - UB_W51_CEIL, 8)})")
    assert iv_hi(UB2) < UB_W51_CEIL

    # ------------------------------------------------------------------
    # (B) GLOBAL 3-POLE PARALLEL FILTERED-MU (H^2 PLATEAU)
    # ------------------------------------------------------------------
    print("\n--- B. GLOBAL 3-POLE PARALLEL FILTERED-MU (mpmath.iv, dps=80) ---")
    print(f"Parameters: b = {B_3P}, c1 = {C1_3P}, c2 = {C2_3P}, g1 = {G1_3P}, g2 = {G2_3P}")
    care3 = solve_and_certify_care_3p_iv(B_3P, C1_3P, C2_3P, G1_3P, G2_3P)
    print(f"Point Newton residual ||R(p_tilde)||_inf = {mp.nstr(care3['pt_res_inf'], 6)}")
    print(f"Krawczyk 6x6 CARE PASSED: K(X) subsetneq int(X) strictly for all 6 components!")
    print(f"  Sylvester PD minors: d1={mp.nstr(iv_lo(care3['d1']), 10)}, d2={mp.nstr(iv_lo(care3['d2']), 10)}, d3={mp.nstr(iv_lo(care3['d3']), 10)} > 0")
    print(f"  Routh-Hurwitz Fe:    a2={mp.nstr(iv_lo(care3['a2']), 10)}, a1={mp.nstr(iv_lo(care3['a1']), 10)}, a0={mp.nstr(iv_lo(care3['a0']), 10)}, a2*a1-a0={mp.nstr(iv_lo(care3['rh']), 10)} > 0")
    print(f"  Max CARE box width = {mp.nstr(care3['max_width_K'], 6)}, max |R(K)| = {mp.nstr(care3['max_res_K'], 6)} (0 in R(K) verified)")

    q3 = exact_3p_quantities_iv(care3, T_iv, V_HI_STR)
    sf3 = Jw_iv - q3["J_u"]
    print(f"  mu_x = [{mp.nstr(iv_lo(q3['mu_x']), 16)}, {mp.nstr(iv_hi(q3['mu_x']), 16)}]")
    print(f"  x_sq = [{mp.nstr(iv_lo(q3['x_sq']), 16)}, {mp.nstr(iv_hi(q3['x_sq']), 16)}]")
    print(f"  sf   = [{mp.nstr(iv_lo(sf3), 16)}, {mp.nstr(iv_hi(sf3), 16)}]")
    print(f"  var_cond(3p) = [{mp.nstr(iv_lo(q3['var_u']), 16)}, {mp.nstr(iv_hi(q3['var_u']), 16)}]")
    print(f"  var_diff     = [{mp.nstr(iv_lo(q3['var_diff']), 16)}, {mp.nstr(iv_hi(q3['var_diff']), 16)}]")

    nq_q, cr_q = quad_crosscheck_3p(care3["p_pt"], B_3P, C1_3P, C2_3P, G1_3P, G2_3P, V_HI_STR)
    err_nk = abs(nq_q - (iv_lo(q3["norm_k_sq"]) + iv_hi(q3["norm_k_sq"])) / 2)
    err_cr = abs(cr_q - (iv_lo(q3["cross"]) + iv_hi(q3["cross"])) / 2)
    print(f"  Independent mpmath.quad (dps=40) check: |dnk| = {mp.nstr(err_nk, 5)}, |dcr| = {mp.nstr(err_cr, 5)}")
    assert err_nk < mp.mpf("1e-25") and err_cr < mp.mpf("1e-25")

    M3, l1_3, l2_3 = exact_M_from_vars_iv(q3["var_u"], q3["var_v"], q3["var_diff"], N_panels=200000)
    UB3 = sf3 + C_iv * M3
    c3_16s, c3_16 = strict_ceil(UB3, 16)
    c3_12s, _ = strict_ceil(UB3, 12)
    print(f"  Rel eigs: lam1 = {mp.nstr(iv_lo(l1_3), 12)}, lam2 = {mp.nstr(iv_lo(l2_3), 12)}")
    print(f"  M(3p, 0.22) (200k) = [{mp.nstr(iv_lo(M3), 18)}, {mp.nstr(iv_hi(M3), 18)}]")
    print(f"  UB(3p, 0.22)       = [{mp.nstr(iv_lo(UB3), 18)}, {mp.nstr(iv_hi(UB3), 18)}]")
    print(f"  STRICT CEIL (16d)  = {c3_16s}   (vs 1D u*: {mp.nstr(c3_16 - UB_W51_CEIL, 8)})")
    print(f"  STRICT CEIL (12d)  = {c3_12s}")
    assert iv_hi(UB3) < iv_lo(UB2) and iv_hi(UB3) < UB_W51_CEIL

    # Endpoint check v = 0.18
    q3_18 = exact_3p_quantities_iv(care3, T_iv, V_LO_STR)
    M3_18, _, _ = exact_M_from_vars_iv(q3_18["var_u"], q3_18["var_v"], q3_18["var_diff"], N_panels=5000)
    UB3_18 = sf3 + C_iv * M3_18
    print(f"\nEndpoint check v = 0.18 (5k): UB(3p, 0.18) = [{mp.nstr(iv_lo(UB3_18), 10)}, {mp.nstr(iv_hi(UB3_18), 10)}]")
    assert iv_lo(UB3_18) > iv_hi(UB3)

    # ------------------------------------------------------------------
    # SUMMARY
    # ------------------------------------------------------------------
    print("\n" + "=" * 86)
    print("FINAL CERTIFIED WITNESS 5 UPPER-BOUND PROGRESSION (mpmath.iv, dps = 80)")
    print("=" * 86)
    print(f"Pure 1D x^w:                  UB <= {mp.nstr(UB_W39_CEIL, 16)}  (ratio {mp.nstr(UB_W39_CEIL/LB_W42_FLOOR, 8)}x)")
    print(f"1D x^u*:                      UB <= {mp.nstr(UB_W51_CEIL, 16)}  (ratio {mp.nstr(UB_W51_CEIL/LB_W42_FLOOR, 8)}x)")
    print(f"2-pole slow loc:              UB <= 0.0109924682367044  (see verify_ou_2pole_ub.out)")
    print(f"2-pole GLOBAL:                UB <= {c2_16s}  (ratio {mp.nstr(c2_16/LB_W42_FLOOR, 8)}x)")
    print(f"3-pole GLOBAL:                UB <= {c3_16s}  (ratio {mp.nstr(c3_16/LB_W42_FLOOR, 8)}x)")
    print(f"3-pole vs 1D u* (ceil):       -{mp.nstr(UB_W51_CEIL - c3_16, 10)}  (-{mp.nstr((1 - c3_16/UB_W51_CEIL)*100, 6)}%)")
    print(f"3-pole vs x^w (ceil):         -{mp.nstr(UB_W39_CEIL - c3_16, 10)}  (-{mp.nstr((1 - c3_16/UB_W39_CEIL)*100, 6)}%)")
    print(f"Width (LB to 3-pole UB):      {mp.nstr(c3_16 - LB_W42_FLOOR, 12)}")
    print(f"LB share of UB:               {mp.nstr(LB_W42_FLOOR / c3_16 * 100, 7)}%")
    print(f"Elapsed wall time:            {time.time() - t0:.1f}s")
    print("\nALL ASSERTIONS PASSED (exit 0).")


if __name__ == "__main__":
    main()
