#!/usr/bin/env python3
"""
Recomputes the first-order slope that the verifier of the nonlinear improvement
(verify_g5_loc_band_repaired.py) reads from a stored record.

Outward-rounded interval arithmetic (mpmath.iv, 80 digits). The only inputs are
the decimal parameters in the modules of the directory upstream/. The slope is
  s1 = (slope of the switch term, chaos orders 3, 5, ...)
     + (slope of the filter response, orders 3 and 5 in closed form,
        orders 7 to 49 by an interval grid, higher orders by a geometric tail),
and a second value subtracts the part with time lag of at least 44.
Both upper ends are compared with the record. The lower ends of the record are
not lower bounds, because its first term is a rounded upper end used as a point;
the enclosures printed here are two-sided. The verifier uses upper ends only.

The program evaluates formulas for the slope. It does not prove them.
Exit code 0 only if every check holds; 1 otherwise.
Usage: python3 verify_slope_823.py [--base-dir DIR]
"""
import argparse
import json
import math
import os
import sys

sys.dont_write_bytecode = True
if not __debug__:
    sys.exit("Run without -O: the imported modules check their results with assert.")
import mpmath as mp

ap = argparse.ArgumentParser()
ap.add_argument("--base-dir", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "upstream"))
BASE = ap.parse_args().base_dir
sys.path.insert(0, BASE)
import verify_hermite_ub_proof as w58
import verify_gaussodd_iv_ub as w60

mp.mp.dps = 110
mp.iv.dps = 80
iv_lo, iv_hi, fmt_iv = w58.iv_lo, w58.iv_hi, w58.fmt_iv
A_IV, SIG_IV, SIG_SQ_IV, C_IV = w58.A_IV, w58.SIG_IV, w58.SIG_SQ_IV, w58.C_IV


def require(ok, what):
    if not ok:
        raise RuntimeError("check failed: " + what)


def iv_abs_hi(x):
    return max(abs(iv_lo(x)), abs(iv_hi(x)))


def iv_hull(a, b):
    return mp.iv.mpf([min(iv_lo(a), iv_lo(b)), max(iv_hi(a), iv_hi(b))])


def eye3_iv():
    return [[mp.iv.mpf("1") if i == j else mp.iv.mpf("0") for j in range(3)] for i in range(3)]


def mat_mul_iv(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][r] * B[r][j] for r in range(k)) for j in range(m)] for i in range(n)]


def mat_T_iv(A):
    n, m = len(A), len(A[0])
    return [[A[j][i] for j in range(n)] for i in range(m)]


def mat_add_iv(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_iv(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def frob_norm_iv(M):
    return mp.iv.sqrt(sum(M[i][j] * M[i][j] for i in range(len(M)) for j in range(len(M[0]))))


def vec_norm2_iv(v):
    return mp.iv.sqrt(sum(x * x for x in v))


def max_abs_entry_iv(M):
    return max(iv_abs_hi(M[i][j]) for i in range(len(M)) for j in range(len(M[0])))


def trace3_iv(M):
    return M[0][0] + M[1][1] + M[2][2]


def det3_iv(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def inv3_iv(M):
    d = det3_iv(M)
    require(not (iv_lo(d) <= 0 <= iv_hi(d)), 'not (iv_lo(d) <= 0 <= iv_hi(d))')
    inv_d = mp.iv.mpf("1") / d
    return [
        [
            (M[1][1] * M[2][2] - M[1][2] * M[2][1]) * inv_d,
            (M[0][2] * M[2][1] - M[0][1] * M[2][2]) * inv_d,
            (M[0][1] * M[1][2] - M[0][2] * M[1][1]) * inv_d,
        ],
        [
            (M[1][2] * M[2][0] - M[1][0] * M[2][2]) * inv_d,
            (M[0][0] * M[2][2] - M[0][2] * M[2][0]) * inv_d,
            (M[0][2] * M[1][0] - M[0][0] * M[1][2]) * inv_d,
        ],
        [
            (M[1][0] * M[2][1] - M[1][1] * M[2][0]) * inv_d,
            (M[0][1] * M[2][0] - M[0][0] * M[2][1]) * inv_d,
            (M[0][0] * M[1][1] - M[0][1] * M[1][0]) * inv_d,
        ],
    ]


def is_spd_sylvester_iv(M):
    d1 = M[0][0]
    d2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    d3 = det3_iv(M)
    return bool(iv_lo(d1) > 0 and iv_lo(d2) > 0 and iv_lo(d3) > 0)


def expm_hurwitz_iv(eigs, V, W, t_iv):
    exp_diag = [mp.iv.exp(-eigs[i] * t_iv) for i in range(3)]
    return [[sum(V[i][r] * exp_diag[r] * W[r][j] for r in range(3)) for j in range(3)] for i in range(3)]


def solve_lyap_sym_3x3_via_eig_iv(eigs, V, W, Q_rhs):
    VT = mat_T_iv(V)
    WT = mat_T_iv(W)
    G = mat_mul_iv(VT, mat_mul_iv(Q_rhs, V))
    Y = [[G[i][j] / (eigs[i] + eigs[j]) for j in range(3)] for i in range(3)]
    X = mat_mul_iv(WT, mat_mul_iv(Y, W))
    return [[(X[i][j] + X[j][i]) / mp.iv.mpf("2") for j in range(3)] for i in range(3)]


def drop_exact_a_iv(terms):
    out = []
    for c, r in terms:
        if iv_lo(r - A_IV) <= 0 <= iv_hi(r - A_IV):
            # Must verify coefficient is algebraically zero before dropping!
            require(iv_lo(c) <= 0 <= iv_hi(c) and iv_abs_hi(c) < mp.mpf("1e-73"), 'iv_lo(c) <= 0 <= iv_hi(c) and iv_abs_hi(c) < mp.mpf("1e-73")')
        else:
            out.append((c, r))
    return out


def consolidate_iv(terms):
    out = []
    for c, r in terms:
        merged = False
        for i, (co, ro) in enumerate(out):
            if iv_abs_hi(r - ro) < mp.mpf("1e-50"):
                out[i] = (co + c, iv_hull(r, ro))
                merged = True
                break
        if not merged:
            out.append((c, r))
    return out


def convolve_causal_iv(K_modes, f_pos, f_neg, add_id=False):
    f_pos = consolidate_iv(drop_exact_a_iv(f_pos))
    f_neg = consolidate_iv(f_neg)
    g_neg = list(f_neg) if add_id else []
    g_pos = list(f_pos) if add_id else []
    for ck, rk in K_modes:
        for cf, rf in f_neg:
            g_neg.append((ck * cf / (rk + rf), rf))
            g_pos.append((ck * cf / (rk + rf), rk))
        for cf, rf in f_pos:
            diff = rk - rf
            require(not (iv_lo(diff) <= 0 <= iv_hi(diff)), 'not (iv_lo(diff) <= 0 <= iv_hi(diff))')
            g_pos.append((ck * cf / diff, rf))
            g_pos.append((-ck * cf / diff, rk))
    return consolidate_iv(g_pos), consolidate_iv(g_neg)


def slope():
    g1 = mp.iv.mpf(w58.G1_3P_STR)
    g2 = mp.iv.mpf(w58.G2_3P_STR)
    b = mp.iv.mpf(w58.B_3P_STR)
    c1_p = mp.iv.mpf(w58.C1_3P_STR)
    c2_p = mp.iv.mpf(w58.C2_3P_STR)
    c_vec = [b, c1_p, c2_p]
    c_norm = vec_norm2_iv(c_vec)
    e1 = [mp.iv.mpf("1"), mp.iv.mpf("0"), mp.iv.mpf("0")]
    I3 = eye3_iv()
    _, P_star, L_gain, Fe, _ = w58.certify_care_3p_iv(A_IV, SIG_SQ_IV, g1, g2, b, c1_p, c2_p)
    eigs, V, W = w58.eigendecomp_3x3_hurwitz_iv(Fe)
    vw_err = max_abs_entry_iv(mat_sub_iv(mat_mul_iv(V, W), I3))
    require(vw_err < mp.mpf("1e-75"), 'vw_err < mp.mpf("1e-75")')
    alpha_e = eigs[0]
    u0 = P_star[0][0]
    su0 = mp.iv.sqrt(u0)
    R_iv = mp.iv.mpf("1.5") * su0
    gp = w60.gaussodd_props_iv(R_iv, u0)
    psi_inf = gp["psi_inf"]
    lip_R = gp["lip"]
    phi_l2 = gp["phi_l2"]
    phi_l2_sq = gp["phi_l2_sq"]
    alpha_R = gp["alpha_R"]
    E_mats = w58.expm_Fe_coeffs_iv(eigs, V, W)
    gam_modes = [sum(c_vec[i] * E_mats[p][i][j] * L_gain[j] for i in range(3) for j in range(3)) for p in range(3)]
    kf_a = c_vec[0] * L_gain[0] + c_vec[1] * (g1 / (g1 - A_IV)) * L_gain[0] + c_vec[2] * (g2 / (g2 - A_IV)) * L_gain[0]
    kf_1 = c_vec[1] * (L_gain[1] - (g1 / (g1 - A_IV)) * L_gain[0])
    kf_2 = c_vec[2] * (L_gain[2] - (g2 / (g2 - A_IV)) * L_gain[0])
    KF_modes = [(kf_a, A_IV), (kf_1, g1), (kf_2, g2)]

    # Verify Weinstein-Aronszajn identity at multiple test points + exact algebraic zero at p = -a
    wa_err_max = mp.mpf("0")
    for p_str in ["0.5", "1.7", "3.9", "11.3"]:
        pt = mp.iv.mpf(p_str)
        err = (
            (mp.iv.mpf("1") - sum(gam_modes[p] / (pt + eigs[p]) for p in range(3)))
            * (mp.iv.mpf("1") + sum(ck / (pt + rk) for ck, rk in KF_modes))
            - mp.iv.mpf("1")
        )
        wa_err_max = max(wa_err_max, iv_abs_hi(err))
    require(wa_err_max < mp.mpf("1e-75"), 'wa_err_max < mp.mpf("1e-75")')
    zero_a = mp.iv.mpf("1") - sum(gam_modes[p] / (eigs[p] - A_IV) for p in range(3))
    require(iv_lo(zero_a) <= 0 <= iv_hi(zero_a) and iv_abs_hi(zero_a) < mp.mpf("1e-75"), 'iv_lo(zero_a) <= 0 <= iv_hi(zero_a) and iv_abs_hi(zero_a) < mp.mpf("1e')

    ker = w60.build_3pole_kernels_iv(w58.V_HI_IV)
    vu, vv, vd = ker["vu"], ker["vv"], ker["vd"]
    p_e0 = [P_star[j][0] for j in range(3)]
    q_mode = [sum(c_vec[i] * E_mats[p][i][j] * p_e0[j] for i in range(3) for j in range(3)) for p in range(3)]
    Ke0_modes = [(q_mode[p] / (SIG_IV * su0), eigs[p]) for p in range(3)]
    Kee_modes = [(gam_modes[p], eigs[p]) for p in range(3)]

    gam1_p, gam1_n = convolve_causal_iv(KF_modes, ker["h1_pos"], ker["h1_neg"], add_id=True)
    gam2_p, gam2_n = convolve_causal_iv(KF_modes, ker["h2_pos"], ker["h2_neg"], add_id=True)

    norm_gam1_sq = (
        w58.exp_sum_int_0_inf(w58.exp_sum_pow(gam1_p, 2))
        + w58.exp_sum_int_0_inf(w58.exp_sum_pow(gam1_n, 2))
    )
    require(iv_abs_hi(norm_gam1_sq - mp.iv.mpf("1")) < mp.mpf("1e-74"), 'iv_abs_hi(norm_gam1_sq - mp.iv.mpf("1")) < mp.mpf("1e-74")')

    # Verify exact single-pole Markov collapse on s >= 0
    lv_iv = mp.iv.sqrt(SIG_SQ_IV - mp.iv.mpf("2") * A_IV * w58.V_HI_IV) / SIG_IV
    su_iv = mp.iv.sqrt(vu)
    sd_iv = mp.iv.sqrt(vd)
    c1a_exact = (L_gain[0] - lv_iv) / sd_iv
    c2a_exact = -L_gain[0] / su_iv
    non_a_pole_err = mp.mpf("0")
    for terms, c_ref in [(gam1_p, c1a_exact), (gam2_p, c2a_exact)]:
        for c, r in terms:
            if iv_abs_hi(r - A_IV) < mp.mpf("1e-50"):
                non_a_pole_err = max(non_a_pole_err, iv_abs_hi(c - c_ref))
            else:
                non_a_pole_err = max(non_a_pole_err, iv_abs_hi(c))
    require(non_a_pole_err < mp.mpf("1e-74"), 'non_a_pole_err < mp.mpf("1e-74")')

    # Strict interval-hull 2D exponential-sum engine for EXACT k=1 (n=3) AND k=2 (n=5)
    def es2_merge_hull(terms):
        out = {}
        for c, aa, bb in terms:
            if iv_abs_hi(c) == 0:
                continue
            key = (mp.nstr((iv_lo(aa) + iv_hi(aa)) / 2, 30), mp.nstr((iv_lo(bb) + iv_hi(bb)) / 2, 30))
            if key in out:
                co, ao, bo = out[key]
                out[key] = (co + c, iv_hull(ao, aa), iv_hull(bo, bb))
            else:
                out[key] = (c, aa, bb)
        return list(out.values())

    def es2_mul(A_es, B_es):
        return es2_merge_hull([(c1 * c2, a1 + a2, b1 + b2) for c1, a1, b1 in A_es for c2, a2, b2 in B_es])

    def es2_add(A_es, B_es):
        return es2_merge_hull(A_es + B_es)

    def es2_scale(sc, A_es):
        return [(sc * c, aa, bb) for c, aa, bb in A_es]

    def es2_int(terms):
        acc = mp.iv.mpf("0")
        for c, aa, bb in terms:
            require(iv_lo(aa) > 0 and iv_lo(bb) > 0, 'iv_lo(aa) > 0 and iv_lo(bb) > 0')
            acc += c / (aa * bb)
        return acc

    def build_fg_n(n, g_s, k0, ke, diff, bt):
        bt_pow = bt
        for _ in range(n - 2):
            bt_pow = es2_mul(bt_pow, bt)
        bt_n = es2_mul(bt_pow, bt)
        t1 = es2_scale(mp.iv.mpf(n), es2_mul(k0, es2_mul(diff, bt_pow)))
        t2 = es2_scale(mp.iv.mpf("-1"), es2_mul(ke, bt_n))
        return es2_mul(g_s, es2_add(t1, t2))

    def tr_R1(K_m):
        t = []
        for ck, rk in K_m:
            d = rk - A_IV
            t.append((ck * c1a_exact / d, A_IV, A_IV))
            t.append((-ck * c1a_exact / d, A_IV, rk))
        return es2_merge_hull(t)

    def tr_R2(K_m):
        t = []
        for ck, rk in K_m:
            for cg, rg in gam1_n:
                t.append((ck * cg / (rk + rg), rg, mp.iv.mpf("0")))
                t.append((-ck * cg / (rk + rg), rg, rk + rg))
        return es2_merge_hull(t)

    def tr_R3(K_m):
        t = []
        for ck, rk in K_m:
            for cg, rg in gam1_n:
                t.append((ck * cg / (rk + rg), mp.iv.mpf("0"), rk))
                t.append((-ck * cg / (rk + rg), rk + rg, rk))
            d = rk - A_IV
            t.append((ck * c1a_exact / d, mp.iv.mpf("0"), A_IV))
            t.append((-ck * c1a_exact / d, mp.iv.mpf("0"), rk))
        return es2_merge_hull(t)

    bt1, et1 = tr_R1(Ke0_modes), tr_R1(Kee_modes)
    bt2, et2 = tr_R2(Ke0_modes), tr_R2(Kee_modes)
    bt3, et3 = tr_R3(Ke0_modes), tr_R3(Kee_modes)
    d1 = es2_add([(c1a_exact, A_IV, A_IV)], es2_scale(mp.iv.mpf("-1"), et1))
    d2 = es2_add([(cg, rg, mp.iv.mpf("0")) for cg, rg in gam1_n], es2_scale(mp.iv.mpf("-1"), et2))
    d3 = es2_add([(c1a_exact, mp.iv.mpf("0"), A_IV)], es2_scale(mp.iv.mpf("-1"), et3))
    k0_12 = [(c, mp.iv.mpf("0"), r) for c, r in Ke0_modes]
    ke_12 = [(c, mp.iv.mpf("0"), r) for c, r in Kee_modes]
    k0_3 = [(c, r, r) for c, r in Ke0_modes]
    ke_3 = [(c, r, r) for c, r in Kee_modes]
    g1s_1 = [(c1a_exact, A_IV, mp.iv.mpf("0"))]
    g1s_2 = [(c, r, r) for c, r in gam1_n]
    g1s_3 = [(c, r, mp.iv.mpf("0")) for c, r in gam1_n]
    g2s_1 = [(c2a_exact, A_IV, mp.iv.mpf("0"))]
    g2s_2 = [(c, r, r) for c, r in gam2_n]
    g2s_3 = [(c, r, mp.iv.mpf("0")) for c, r in gam2_n]

    # Exact k=1 (n=3) and k=2 (n=5) closed-form evaluations + WA Q-invisibility self-checks!
    c13_exact_iv = -(
        es2_int(build_fg_n(3, g2s_1, k0_12, ke_12, d1, bt1))
        + es2_int(build_fg_n(3, g2s_2, k0_12, ke_12, d2, bt2))
        + es2_int(build_fg_n(3, g2s_3, k0_3, ke_3, d3, bt3))
    )
    E_He4_Sfg3_iv = mp.iv.mpf("24") * (
        w58.exp_sum_int_0_inf(w58.exp_sum_mul(w58.exp_sum_pow(ker["beta_t_pos"], 3), ker["h1_pos"]))
        + w58.exp_sum_int_0_inf(w58.exp_sum_mul(w58.exp_sum_pow(ker["beta_t_neg"], 3), ker["h1_neg"]))
    )
    lhs_k1_chk = mp.iv.mpf("24") * (
        es2_int(build_fg_n(3, g1s_1, k0_12, ke_12, d1, bt1))
        + es2_int(build_fg_n(3, g1s_2, k0_12, ke_12, d2, bt2))
        + es2_int(build_fg_n(3, g1s_3, k0_3, ke_3, d3, bt3))
    )
    wa_k1_id_err = iv_abs_hi(lhs_k1_chk - E_He4_Sfg3_iv)
    require(wa_k1_id_err < mp.mpf("1e-70"), 'wa_k1_id_err < mp.mpf("1e-70")')

    c15_exact_iv = -(
        es2_int(build_fg_n(5, g2s_1, k0_12, ke_12, d1, bt1))
        + es2_int(build_fg_n(5, g2s_2, k0_12, ke_12, d2, bt2))
        + es2_int(build_fg_n(5, g2s_3, k0_3, ke_3, d3, bt3))
    )
    E_He6_Sfg5_iv = mp.iv.mpf("720") * (
        w58.exp_sum_int_0_inf(w58.exp_sum_mul(w58.exp_sum_pow(ker["beta_t_pos"], 5), ker["h1_pos"]))
        + w58.exp_sum_int_0_inf(w58.exp_sum_mul(w58.exp_sum_pow(ker["beta_t_neg"], 5), ker["h1_neg"]))
    )
    lhs_k2_chk = mp.iv.mpf("720") * (
        es2_int(build_fg_n(5, g1s_1, k0_12, ke_12, d1, bt1))
        + es2_int(build_fg_n(5, g1s_2, k0_12, ke_12, d2, bt2))
        + es2_int(build_fg_n(5, g1s_3, k0_3, ke_3, d3, bt3))
    )
    wa_k2_id_err = iv_abs_hi(lhs_k2_chk - E_He6_Sfg5_iv)
    require(wa_k2_id_err < mp.mpf("1e-68"), 'wa_k2_id_err < mp.mpf("1e-68")')

    def sup_1d_weighted_iv(terms, weight_rate_iv, L_sup=mp.iv.mpf("8.0"), N_sup=800):
        """
        Rigorous outward-rounded (lb, ub) on sup_{x >= 0} |e^{+weight_rate * x} * sum_i c_i e^{-r_i * x}|
        using Moore's centered mean-value interval inclusion f(xm) + f'(xbox)*(xbox - xm) on [0, L_sup] + tail.
        """
        shifted = []
        inf_lim_terms = []
        for c, r in terms:
            if iv_abs_hi(r - weight_rate_iv) < mp.mpf("1e-50"):
                shifted.append((c, mp.iv.mpf("0")))
                inf_lim_terms.append(c)
            else:
                rs = r - weight_rate_iv
                require(iv_lo(rs) >= 0, 'iv_lo(rs) >= 0')
                shifted.append((c, rs))
        h_s = L_sup / N_sup
        mx_ub = mp.mpf("0")
        mx_lb = mp.mpf("0")
        if inf_lim_terms:
            c_inf = sum(inf_lim_terms)
            if iv_lo(c_inf) > 0:
                mx_lb = max(mx_lb, iv_lo(c_inf))
            elif iv_hi(c_inf) < 0:
                mx_lb = max(mx_lb, -iv_hi(c_inf))
        for idx in range(N_sup):
            xa = mp.iv.mpf(idx) * h_s
            xb = mp.iv.mpf(idx + 1) * h_s
            xm = (mp.iv.mpf(idx) + mp.iv.mpf("0.5")) * h_s
            xbox = mp.iv.mpf([iv_lo(xa), iv_hi(xb)])
            dx_box = xbox - xm
            val_mid = sum(c * mp.iv.exp(-rs * xm) for c, rs in shifted)
            dval_box = sum((-c * rs) * mp.iv.exp(-rs * xbox) for c, rs in shifted)
            val_mvt = val_mid + dval_box * dx_box
            mx_ub = max(mx_ub, iv_abs_hi(val_mvt))
            if iv_lo(val_mid) > 0:
                mx_lb = max(mx_lb, iv_lo(val_mid))
            elif iv_hi(val_mid) < 0:
                mx_lb = max(mx_lb, -iv_hi(val_mid))
        tail_ub = sum(iv_abs_hi(c) * iv_hi(mp.iv.exp(-rs * L_sup)) for c, rs in shifted)
        return mx_lb, max(mx_ub, tail_ub)

    _, g1n_sup_plain = sup_1d_weighted_iv(gam1_n, mp.iv.mpf("0"))
    k0_L1_iv = sum(mp.iv.mpf(iv_abs_hi(c)) / r for c, r in Ke0_modes)
    ke_L1_iv = sum(mp.iv.mpf(iv_abs_hi(c)) / r for c, r in Kee_modes)
    # Repaired, 100%-rigorous k = 3..24 envelope using Moore's centered 2D mean-value interval-box inclusion
    # F(um, vm) + dF/du(ub, vm)*(ub - um) + dF/dv(ub, vb)*(vb - vm) on R_2 and R_3 + repaired R_1 bound,
    # accumulated completely in outward-rounded mpmath.iv:
    v_xi = w58.exp_sum_int_0_inf(w58.exp_sum_pow(Ke0_modes, 2))
    sqrt_v_xi = mp.iv.sqrt(v_xi)
    svxi_hi = iv_hi(sqrt_v_xi)
    c1a_abs_iv = mp.iv.mpf(iv_abs_hi(c1a_exact))
    c2a_abs_iv = mp.iv.mpf(iv_abs_hi(c2a_exact))
    c1a_abs_hi = iv_hi(c1a_abs_iv)

    # Repaired R1 1D centered mean-value interval-box bounds on f1(v) and |e^{-a*v} - e1(v)|:
    N_1d = 400
    L_1d = mp.iv.mpf("10.0")
    h_1d = L_1d / N_1d
    f1_max_hi = mp.mpf("0")
    d1_true_max_hi = mp.mpf("0")
    for idx in range(N_1d):
        va = mp.iv.mpf(idx) * h_1d
        vb = mp.iv.mpf(idx + 1) * h_1d
        vm = (mp.iv.mpf(idx) + mp.iv.mpf("0.5")) * h_1d
        vbox = mp.iv.mpf([iv_lo(va), iv_hi(vb)])
        dv_box = vbox - vm
        f1_mid = sum(ck / (rk - A_IV) * (mp.iv.exp(-A_IV * vm) - mp.iv.exp(-rk * vm)) for ck, rk in Ke0_modes)
        df1_box = sum(ck / (rk - A_IV) * (-A_IV * mp.iv.exp(-A_IV * vbox) + rk * mp.iv.exp(-rk * vbox)) for ck, rk in Ke0_modes)
        f1_mvt = f1_mid + df1_box * dv_box
        # Exact identity: e^{-a*v} - e_1(v) == sum_p (gam_p / (lam_p - a)) * e^{-lam_p * v}
        d1_mid = sum(ck / (rk - A_IV) * mp.iv.exp(-rk * vm) for ck, rk in Kee_modes)
        dd1_box = sum((-ck * rk / (rk - A_IV)) * mp.iv.exp(-rk * vbox) for ck, rk in Kee_modes)
        d1_mvt = d1_mid + dd1_box * dv_box
        f1_max_hi = max(f1_max_hi, iv_abs_hi(f1_mvt))
        d1_true_max_hi = max(d1_true_max_hi, iv_abs_hi(d1_mvt))
    f1_tail_hi = iv_hi(mp.iv.exp(-A_IV * L_1d) * sum(mp.iv.mpf(iv_abs_hi(ck)) / (rk - A_IV) for ck, rk in Ke0_modes))
    d1_tail_hi = iv_hi(mp.iv.exp(-alpha_e * L_1d) * sum(mp.iv.mpf(iv_abs_hi(ck)) / (rk - A_IV) for ck, rk in Kee_modes))
    f1_max_iv = mp.iv.mpf(max(f1_max_hi, f1_tail_hi))
    d1_true_max_iv = mp.iv.mpf(max(d1_true_max_hi, d1_tail_hi))
    b1_env_iv = c1a_abs_iv * f1_max_iv
    require(iv_hi(b1_env_iv) < svxi_hi, 'iv_hi(b1_env_iv) < svxi_hi')
    d1_env_iv = c1a_abs_iv * d1_true_max_iv
    I_R1_1_iv = c2a_abs_iv * d1_env_iv * k0_L1_iv / (mp.iv.mpf("2") * A_IV)
    I_R1_2_iv = c2a_abs_iv * ke_L1_iv / (mp.iv.mpf("4") * A_IV)  # n >= 3 => int e^{-(n+1)a u} du <= 1/(4a)

    # Moore's centered 2D mean-value interval-box enclosure on [0, L_23]^2 for R2 and R3 (N_box = 60, pure mpmath.iv,
    # with 1D exponential tables precomputed across the 60 grid cells for fast execution):
    L_23 = mp.iv.mpf("5.0")
    N_box = 60
    h_box = L_23 / N_box
    area_box_iv = h_box * h_box

    def eval_exp_raw(terms, x):
        return sum(c * mp.iv.exp(-r * x) for c, r in terms)

    def eval_exp_mvt_1d(terms, xm, xbox):
        dterms = [(-c * r, r) for c, r in terms]
        return eval_exp_raw(terms, xm) + eval_exp_raw(dterms, xbox) * (xbox - xm)

    u_mids = [(mp.iv.mpf(i) + mp.iv.mpf("0.5")) * h_box for i in range(N_box)]
    u_boxes = [mp.iv.mpf([iv_lo(mp.iv.mpf(i) * h_box), iv_hi(mp.iv.mpf(i + 1) * h_box)]) for i in range(N_box)]
    du_boxes = [u_boxes[i] - u_mids[i] for i in range(N_box)]

    # Precompute 1D exponential lookup tables for R2 and R3 centered mean-value inclusions:
    exp_rg_um = [[mp.iv.exp(-rg * u_mids[i]) for _, rg in gam1_n] for i in range(N_box)]
    exp_rg_ub = [[mp.iv.exp(-rg * u_boxes[i]) for _, rg in gam1_n] for i in range(N_box)]

    def precomp_R23_tables(K_m):
        one = mp.iv.mpf("1")
        # R2: (k, g) coefficients and v-tables
        c_kg = [[ck * cg / (rk + rg) for cg, rg in gam1_n] for ck, rk in K_m]
        rg_c_kg = [[(-rg * ck * cg / (rk + rg)) for cg, rg in gam1_n] for ck, rk in K_m]
        rk_c_kg = [[(-rk * ck * cg / (rk + rg)) for cg, rg in gam1_n] for ck, rk in K_m]
        om_exp_rkg_vm = [[[one - mp.iv.exp(-(rk + rg) * u_mids[j]) for _, rg in gam1_n] for _, rk in K_m] for j in range(N_box)]
        om_exp_rkg_ub = [[[one - mp.iv.exp(-(rk + rg) * u_boxes[i]) for _, rg in gam1_n] for _, rk in K_m] for i in range(N_box)]
        exp_rk_vm = [[mp.iv.exp(-rk * u_mids[j]) for _, rk in K_m] for j in range(N_box)]
        exp_rk_vb = [[mp.iv.exp(-rk * u_boxes[j]) for _, rk in K_m] for j in range(N_box)]
        r3_a_mid = [
            sum(ck * c1a_exact / (rk - A_IV) * (mp.iv.exp(-A_IV * u_mids[j]) - mp.iv.exp(-rk * u_mids[j])) for ck, rk in K_m)
            for j in range(N_box)
        ]
        r3_a_dv = [
            sum(ck * c1a_exact / (rk - A_IV) * (-A_IV * mp.iv.exp(-A_IV * u_boxes[j]) + rk * mp.iv.exp(-rk * u_boxes[j])) for ck, rk in K_m)
            for j in range(N_box)
        ]
        Km_mvt = [eval_exp_mvt_1d(K_m, u_mids[j], u_boxes[j]) for j in range(N_box)]
        return {
            "K_m": K_m, "c_kg": c_kg, "rg_c_kg": rg_c_kg, "rk_c_kg": rk_c_kg,
            "om_exp_rkg_vm": om_exp_rkg_vm, "om_exp_rkg_ub": om_exp_rkg_ub,
            "exp_rk_vm": exp_rk_vm, "exp_rk_vb": exp_rk_vb,
            "r3_a_mid": r3_a_mid, "r3_a_dv": r3_a_dv, "Km_mvt": Km_mvt,
        }

    tab_k0 = precomp_R23_tables(Ke0_modes)
    tab_ke = precomp_R23_tables(Kee_modes)
    n_k0, n_g1 = len(Ke0_modes), len(gam1_n)

    def eval_bt_R2_fast(tab, i, j, g1_uv_mvt):
        f_mid = mp.iv.mpf("0")
        df_du = mp.iv.mpf("0")
        c_kg, rg_c_kg = tab["c_kg"], tab["rg_c_kg"]
        om_vm = tab["om_exp_rkg_vm"][j]
        e_um, e_ub = exp_rg_um[i], exp_rg_ub[i]
        for ki in range(n_k0):
            for gi in range(n_g1):
                f_mid += c_kg[ki][gi] * e_um[gi] * om_vm[ki][gi]
                df_du += rg_c_kg[ki][gi] * e_ub[gi] * om_vm[ki][gi]
        df_dv = tab["Km_mvt"][j] * g1_uv_mvt
        return f_mid + df_du * du_boxes[i] + df_dv * du_boxes[j]

    def eval_bt_R3_fast(tab, i, j, K_ub_vm_mvt, g1_u_mvt):
        f_mid = tab["r3_a_mid"][j]
        df_dv = tab["r3_a_dv"][j]
        c_kg, rk_c_kg = tab["c_kg"], tab["rk_c_kg"]
        om_um_ok = tab["om_exp_rkg_vm"][i]
        om_ub_ok = tab["om_exp_rkg_ub"][i]
        e_vm, e_vb = tab["exp_rk_vm"][j], tab["exp_rk_vb"][j]
        for ki in range(len(tab["K_m"])):
            for gi in range(n_g1):
                f_mid += c_kg[ki][gi] * e_vm[ki] * om_um_ok[ki][gi]
                df_dv += rk_c_kg[ki][gi] * e_vb[ki] * om_ub_ok[ki][gi]
        df_du = K_ub_vm_mvt * g1_u_mvt
        return f_mid + df_du * du_boxes[i] + df_dv * du_boxes[j]

    g1u_mvt = [eval_exp_mvt_1d(gam1_n, u_mids[i], u_boxes[i]) for i in range(N_box)]
    g2u_boxes_iv = [mp.iv.mpf(iv_abs_hi(eval_exp_mvt_1d(gam2_n, u_mids[i], u_boxes[i]))) for i in range(N_box)]
    k0v_boxes_iv = [mp.iv.mpf(iv_abs_hi(tab_k0["Km_mvt"][j])) for j in range(N_box)]
    kev_boxes_iv = [mp.iv.mpf(iv_abs_hi(tab_ke["Km_mvt"][j])) for j in range(N_box)]
    g1v_pos_mvt = [c1a_exact * mp.iv.exp(-A_IV * u_boxes[j]) for j in range(N_box)]
    # Sum index i + j ranges over 0 .. 2*N_box - 2 (only 119 1D evaluations instead of 3,600!)
    g1_uv_table = [
        eval_exp_mvt_1d(gam1_n, (mp.iv.mpf(s) + mp.iv.mpf("1.0")) * h_box, mp.iv.mpf([iv_lo(mp.iv.mpf(s) * h_box), iv_hi(mp.iv.mpf(s + 2) * h_box)]))
        for s in range(2 * N_box - 1)
    ]
    g2_uv_table = [
        mp.iv.mpf(iv_abs_hi(eval_exp_mvt_1d(gam2_n, (mp.iv.mpf(s) + mp.iv.mpf("1.0")) * h_box, mp.iv.mpf([iv_lo(mp.iv.mpf(s) * h_box), iv_hi(mp.iv.mpf(s + 2) * h_box)]))))
        for s in range(2 * N_box - 1)
    ]
    k0_uv_table = [
        mp.iv.mpf(iv_abs_hi(eval_exp_mvt_1d(Ke0_modes, (mp.iv.mpf(s) + mp.iv.mpf("1.0")) * h_box, mp.iv.mpf([iv_lo(mp.iv.mpf(s) * h_box), iv_hi(mp.iv.mpf(s + 2) * h_box)]))))
        for s in range(2 * N_box - 1)
    ]
    ke_uv_table = [
        mp.iv.mpf(iv_abs_hi(eval_exp_mvt_1d(Kee_modes, (mp.iv.mpf(s) + mp.iv.mpf("1.0")) * h_box, mp.iv.mpf([iv_lo(mp.iv.mpf(s) * h_box), iv_hi(mp.iv.mpf(s + 2) * h_box)]))))
        for s in range(2 * N_box - 1)
    ]

    r23_repaired_panels_iv = []
    for i in range(N_box):
        um, ub = u_mids[i], u_boxes[i]
        for j in range(N_box):
            vm = u_mids[j]
            s_ij = i + j
            g1_uv_mvt = g1_uv_table[s_ij]
            # R2 box (100% FTC mean-value interval inclusion)
            g2uv_iv = g2_uv_table[s_ij]
            b2_iv = mp.iv.mpf(min(iv_abs_hi(eval_bt_R2_fast(tab_k0, i, j, g1_uv_mvt)), svxi_hi))
            d2_iv = mp.iv.mpf(iv_abs_hi(g1u_mvt[i] - eval_bt_R2_fast(tab_ke, i, j, g1_uv_mvt)))
            w_r2_iv = area_box_iv * g2uv_iv
            r23_repaired_panels_iv.append((b2_iv, w_r2_iv * k0v_boxes_iv[j] * d2_iv, w_r2_iv * kev_boxes_iv[j]))
            # R3 box (100% FTC mean-value interval inclusion)
            k0_ub_vm = eval_exp_mvt_1d(Ke0_modes, um + vm, ub + vm)
            ke_ub_vm = eval_exp_mvt_1d(Kee_modes, um + vm, ub + vm)
            b3_iv = mp.iv.mpf(min(iv_abs_hi(eval_bt_R3_fast(tab_k0, i, j, k0_ub_vm, g1u_mvt[i])), svxi_hi))
            d3_iv = mp.iv.mpf(iv_abs_hi(g1v_pos_mvt[j] - eval_bt_R3_fast(tab_ke, i, j, ke_ub_vm, g1u_mvt[i])))
            w_r3_iv = area_box_iv * g2u_boxes_iv[i]
            r23_repaired_panels_iv.append((b3_iv, w_r3_iv * k0_uv_table[s_ij] * d3_iv, w_r3_iv * ke_uv_table[s_ij]))

    C_gam2_neg_iv = sum(mp.iv.mpf(iv_abs_hi(c)) for c, _ in gam2_n)
    C_k0_iv = sum(mp.iv.mpf(iv_abs_hi(c)) for c, _ in Ke0_modes)
    C_ke_iv = sum(mp.iv.mpf(iv_abs_hi(c)) for c, _ in Kee_modes)
    e_L23_iv = mp.iv.exp(-alpha_e * L_23)
    g1n_sup_plain_iv = mp.iv.mpf(g1n_sup_plain)
    max_g1_c1a_iv = mp.iv.mpf(max(g1n_sup_plain, c1a_abs_hi))
    d2_ext_iv = g1n_sup_plain_iv * (mp.iv.mpf("1") + ke_L1_iv)
    d3_ext_iv = c1a_abs_iv + ke_L1_iv * max_g1_c1a_iv
    I_ext_1_iv = ((C_gam2_neg_iv * (d2_ext_iv + d3_ext_iv) * C_k0_iv) / (alpha_e * alpha_e)) * (mp.iv.mpf("2") * e_L23_iv)
    I_ext_2_iv = (mp.iv.mpf("2") * C_gam2_neg_iv * C_ke_iv / (alpha_e * alpha_e)) * (mp.iv.mpf("2") * e_L23_iv)

    def c1n_repaired_ub_iv(k):
        n = 2 * k + 1
        n_iv = mp.iv.mpf(n)
        acc = n_iv * I_R1_1_iv * (b1_env_iv ** (n - 1)) + I_R1_2_iv * (b1_env_iv ** n)
        for bh, w1h, w2h in r23_repaired_panels_iv:
            acc += n_iv * w1h * (bh ** (n - 1)) + w2h * (bh ** n)
        acc += n_iv * I_ext_1_iv * (sqrt_v_xi ** (n - 1)) + I_ext_2_iv * (sqrt_v_xi ** n)
        return acc

    M13_iv = w60.M_jk_gen_iv(1, 3, vu, vv, vd, R=10, n_panels=800)
    M15_iv = w60.M_jk_gen_iv(1, 5, vu, vv, vd, R=10, n_panels=800)
    m_gen_ratio_iv = mp.iv.mpf("1") / mp.iv.sqrt(mp.iv.mpf("2") * mp.iv.pi)

    ds1_k1_exact_iv = C_IV * (gp["a_coeff"](1) / mp.iv.sqrt(mp.iv.mpf("6"))) * M13_iv * c13_exact_iv
    ds1_k2_exact_iv = C_IV * (gp["a_coeff"](2) / mp.iv.sqrt(mp.iv.mpf("120"))) * M15_iv * c15_exact_iv
    # Sanity self-check: exact closed-form k=2 magnitude strictly enclosed by our repaired 2D MVT envelope at k=2!
    ds1_k2_env_chk_iv = C_IV * mp.iv.mpf(iv_abs_hi(gp["a_coeff"](2))) * m_gen_ratio_iv * c1n_repaired_ub_iv(2)
    require(iv_abs_hi(ds1_k2_exact_iv) <= iv_hi(ds1_k2_env_chk_iv), 'iv_abs_hi(ds1_k2_exact_iv) <= iv_hi(ds1_k2_env_chk_iv)')

    ds1_k3_to_24_rep_iv = mp.iv.mpf("0")
    for k in range(3, 25):
        ds1_k3_to_24_rep_iv += C_IV * mp.iv.mpf(iv_abs_hi(gp["a_coeff"](k))) * m_gen_ratio_iv * c1n_repaired_ub_iv(k)
    ds1_k3_to_24_rep = iv_hi(ds1_k3_to_24_rep_iv)

    K_geo = 25
    W1_tot_iv = I_R1_1_iv + sum(w1h for _, w1h, _ in r23_repaired_panels_iv) + I_ext_1_iv
    W2_tot_iv = I_R1_2_iv + sum(w2h for _, _, w2h in r23_repaired_panels_iv) + I_ext_2_iv
    xi_geo_iv = gp["q"] * v_xi
    require(iv_hi(xi_geo_iv) < mp.mpf("1"), 'iv_hi(xi_geo_iv) < mp.mpf("1")')
    geom_tail_25_iv = mp.iv.mpf("4") * mp.iv.mpf((K_geo + 1) ** 2) * (xi_geo_iv ** K_geo) / ((mp.iv.mpf("1") - xi_geo_iv) ** 3)
    ds1_kge25_rep_iv = C_IV * gp["pref"] * m_gen_ratio_iv * (mp.iv.mpf("4") * W1_tot_iv + mp.iv.mpf("2") * W2_tot_iv * sqrt_v_xi) * geom_tail_25_iv
    ds1_kge25_rep = iv_hi(ds1_kge25_rep_iv)

    delta_kge3_rep = iv_hi(ds1_k3_to_24_rep_iv + ds1_kge25_rep_iv)
    delta_s1_phi_repaired_iv = ds1_k1_exact_iv + ds1_k2_exact_iv + mp.iv.mpf([-delta_kge3_rep, delta_kge3_rep])
    # Slope at a constant switch function: chaos orders 3 and 5 enclosed, orders 7 and above bounded.
    tdata = w60.compute_piecewise_tail_data_iv(ker, S_cut=12, n_panels=800)
    S_modes = {}
    for k, n, n_pan in [(1, 3, 1000), (2, 5, 800)]:
        cjk = w60.compute_cjk_tilde_iv(ker, n)
        acc = mp.iv.mpf("0")
        for j in range(1, n + 2):
            m = n + 1 - j
            acc += cjk[(j, m)] * w60.M_jk_gen_iv(j, m, vu, vv, vd, R=10, n_panels=n_pan)
        S_modes[k] = acc / mp.iv.sqrt(mp.iv.mpf(math.factorial(n)))
    s1_w60_iv = C_IV * (
        gp["a_coeff"](1) * S_modes[1]
        + gp["a_coeff"](2) * S_modes[2]
        + w60.sharp_tail_bound_k_ge_K_iv(gp, tdata, K_start=3, K_exact=20)
    )
    s1_iv = s1_w60_iv + delta_s1_phi_repaired_iv
    L_on = mp.iv.mpf("44.0")
    C_h12_raw_iv = sum(mp.iv.mpf(iv_abs_hi(c)) for c, _ in drop_exact_a_iv(ker["h1_pos"]) + ker["h1_neg"] + drop_exact_a_iv(ker["h2_pos"]) + ker["h2_neg"])
    s1_trunc_fg_iv = C_IV * phi_l2 * C_h12_raw_iv * mp.iv.mpf("2") * mp.iv.exp(-alpha_e * L_on) / alpha_e
    # R1 split (u >= 22) U (v >= 22) for S_phi across ALL k >= 1 (pure outward-rounded mpmath.iv):
    half_Lon = L_on / mp.iv.mpf("2")
    I_R1_1_tail_iv = c2a_abs_iv * d1_env_iv * (
        k0_L1_iv * mp.iv.exp(-mp.iv.mpf("2") * A_IV * half_Lon) / (mp.iv.mpf("2") * A_IV)
        + (C_k0_iv * mp.iv.exp(-alpha_e * half_Lon) / alpha_e) / (mp.iv.mpf("2") * A_IV)
    )
    I_R1_2_tail_iv = c2a_abs_iv * (
        ke_L1_iv * mp.iv.exp(-mp.iv.mpf("4") * A_IV * half_Lon) / (mp.iv.mpf("4") * A_IV)
        + (C_ke_iv * mp.iv.exp(-alpha_e * half_Lon) / alpha_e) / (mp.iv.mpf("4") * A_IV)
    )
    I_R23_1_tail_iv = (C_gam2_neg_iv * (d2_ext_iv + d3_ext_iv) * C_k0_iv / (alpha_e * alpha_e)) * mp.iv.mpf("2") * mp.iv.exp(-alpha_e * L_on)
    I_R23_2_tail_iv = (mp.iv.mpf("2") * C_gam2_neg_iv * C_ke_iv / (alpha_e * alpha_e)) * mp.iv.mpf("2") * mp.iv.exp(-alpha_e * L_on)
    W1_tail44_iv = I_R1_1_tail_iv + I_R23_1_tail_iv
    W2_tail44_iv = I_R1_2_tail_iv + I_R23_2_tail_iv
    geom_all_k1_iv = mp.iv.mpf("4") * (mp.iv.mpf("4") * xi_geo_iv) / ((mp.iv.mpf("1") - xi_geo_iv) ** 3)
    s1_trunc_phi_iv = C_IV * gp["pref"] * m_gen_ratio_iv * (mp.iv.mpf("4") * W1_tail44_iv + mp.iv.mpf("2") * W2_tail44_iv * sqrt_v_xi) * geom_all_k1_iv
    s1_trunc_44_total_ub = iv_hi(s1_trunc_fg_iv + s1_trunc_phi_iv)
    s1_3_iv = s1_iv + mp.iv.mpf([-s1_trunc_44_total_ub, s1_trunc_44_total_ub])
    return s1_w60_iv, s1_iv, s1_3_iv


def main():
    s_switch, s1, s1_3 = slope()
    with open(os.path.join(BASE, "w122_audit_g5_final.json"), encoding="utf-8") as fh:
        rec = json.load(fh)
    r1 = rec["pillar_1_open_surgical_1_audit"]["s1_certified_repaired_iv"]["hi"]
    r3 = rec["surgical_repair_closures"]["regime_II_unconditional_3cyc_Loff34_Lon44"]["s1_3cyc_certified_iv"]["hi"]
    ok = True
    print("switch term          ", fmt_iv(s_switch, 15))
    for name, val, stored in (("slope", s1, r1), ("slope, lag below 44", s1_3, r3)):
        up = iv_hi(val)
        neg = up < 0
        # the record has 18 significant digits, rounded to nearest
        same = abs(up - mp.mpf(stored)) <= mp.mpf("1e-20")
        ok = ok and neg and same
        print(f"{name:21s}", fmt_iv(val, 18))
        print(f"   upper end {mp.nstr(up, 21)}  record {stored}  negative: {neg}  agrees: {same}")
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (RuntimeError, AssertionError) as exc:
        print("FAIL", exc)
        sys.exit(1)
