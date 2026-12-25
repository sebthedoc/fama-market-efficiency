#!/usr/bin/env python3
"""
Regenerates the recorded input w122_audit_g5_final.json of
verify_g5_loc_band_repaired.py, in particular the two interval enclosures of
the slope s1 that the checker reads from it.  The output is written to
w122_regenerated.json; the shipped record is not overwritten.

All inputs are taken from this directory: the four verify_* modules and two
recorded JSON files (w111_signed_chaos.json, w121_g5_surgical.json).  File
names and a few JSON keys are those of the released checker and records.

Below, "earlier bound" means the values recorded in w121_g5_surgical.json.
The script shows that the band claimed there does not survive the corrections
A to E, and then evaluates the corrected bounds in two regimes.
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")

import json
import math
import os
import sys
import time

sys.dont_write_bytecode = True

import mpmath as mp

# Modules shipped beside this script

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_ou_2pole_ub as ou2
import verify_hermite_ub_proof as herm
import verify_gaussodd_iv_ub as gauss
import verify_ks_m2_bound as ksm2

mp.mp.dps = 110
mp.iv.dps = 80
WORKERS = 1

iv_lo = herm.iv_lo
iv_hi = herm.iv_hi
fmt_iv = herm.fmt_iv

A_IV = herm.A_IV
SIG_IV = herm.SIG_IV
SIG_SQ_IV = herm.SIG_SQ_IV
K_IV = herm.K_IV
C_IV = herm.C_IV

UB_REF_STR = gauss.UB_W53_3P_STR
UB_REF_IV = gauss.UB_W53_3P_IV
LB_REF_STR = "0.0048386700609468"

CHAOS_JSON_PATH = os.path.join(HERE, "w111_signed_chaos.json")
EARLIER_JSON_PATH = os.path.join(HERE, "w121_g5_surgical.json")
OUT_DIR = HERE
OUT_JSON = os.path.join(OUT_DIR, "w122_regenerated.json")


def iv_dict(x, digits=20):
    return {
        "lo": mp.nstr(iv_lo(x), digits),
        "hi": mp.nstr(iv_hi(x), digits),
    }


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
    assert not (iv_lo(d) <= 0 <= iv_hi(d)), f"Singular 3x3 matrix: det={fmt_iv(d, 10)}"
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


def dds_moment_2m_root_iv(m, Q_max_iv):
    fac2 = mp.iv.mpf(mp.fac2(2 * m - 1))
    return (fac2 ** (mp.iv.mpf("1") / mp.iv.mpf(2 * m))) * mp.iv.sqrt(Q_max_iv)


def gauss_2m_root_iv(m, var_iv):
    fac2 = mp.iv.mpf(mp.fac2(2 * m - 1))
    return (fac2 ** (mp.iv.mpf("1") / mp.iv.mpf(2 * m))) * mp.iv.sqrt(var_iv)


def drop_exact_a_iv(terms):
    out = []
    for c, r in terms:
        if iv_lo(r - A_IV) <= 0 <= iv_hi(r - A_IV):
            # Must verify coefficient is algebraically zero before dropping!
            assert iv_lo(c) <= 0 <= iv_hi(c) and iv_abs_hi(c) < mp.mpf("1e-73"), (
                f"Attempted to drop non-zero r=a pole: c={fmt_iv(c, 10)}"
            )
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
            assert not (iv_lo(diff) <= 0 <= iv_hi(diff)), f"Resonant pole: {fmt_iv(diff, 6)}"
            g_pos.append((ck * cf / diff, rf))
            g_pos.append((-ck * cf / diff, rk))
    return consolidate_iv(g_pos), consolidate_iv(g_neg)


def main():
    t0 = time.time()
    os.makedirs(OUT_DIR, exist_ok=True)

    print("=" * 104)
    print("LOCALIZED-BAND UPPER BOUND: CORRECTED STAGE BOUNDS AND SLOPE ENCLOSURES")
    print(f"Settings: workers={WORKERS}, dont_write_bytecode={sys.dont_write_bytecode}, mp.dps={mp.mp.dps}, iv.dps={mp.iv.dps}")
    print(f"Benchmarks: reference LB = {LB_REF_STR}   reference UB = {UB_REF_STR}")
    print("=" * 104)

    with open(CHAOS_JSON_PATH, "r", encoding="utf-8") as fh:
        chaos_json = json.load(fh)
    with open(EARLIER_JSON_PATH, "r", encoding="utf-8") as fh:
        earlier_json = json.load(fh)

    # =========================================================================
    # SECTION 1: Baseline 3-pole CARE, T_comm, Sigma_Z and washout
    # =========================================================================
    print("\n--- SECTION 1: BASELINE 3-POLE CARE, T_comm, PYTHAGOREAN Sigma_Z AND WASHOUT ---")
    g1 = mp.iv.mpf(herm.G1_3P_STR)
    g2 = mp.iv.mpf(herm.G2_3P_STR)
    b = mp.iv.mpf(herm.B_3P_STR)
    c1_p = mp.iv.mpf(herm.C1_3P_STR)
    c2_p = mp.iv.mpf(herm.C2_3P_STR)
    c_vec = [b, c1_p, c2_p]
    c_norm = vec_norm2_iv(c_vec)
    e1 = [mp.iv.mpf("1"), mp.iv.mpf("0"), mp.iv.mpf("0")]
    I3 = eye3_iv()

    F_mat = [
        [-A_IV, mp.iv.mpf("0"), mp.iv.mpf("0")],
        [g1, -g1, mp.iv.mpf("0")],
        [g2, mp.iv.mpf("0"), -g2],
    ]
    Q_w = [
        [SIG_SQ_IV, mp.iv.mpf("0"), mp.iv.mpf("0")],
        [mp.iv.mpf("0"), mp.iv.mpf("0"), mp.iv.mpf("0")],
        [mp.iv.mpf("0"), mp.iv.mpf("0"), mp.iv.mpf("0")],
    ]
    R_mat = [[c_vec[i] * c_vec[j] / SIG_SQ_IV for j in range(3)] for i in range(3)]

    _, P_star, L_gain, Fe, _ = herm.certify_care_3p_iv(A_IV, SIG_SQ_IV, g1, g2, b, c1_p, c2_p)
    care_iv_res = max_abs_entry_iv(
        mat_sub_iv(
            mat_add_iv(mat_add_iv(mat_mul_iv(F_mat, P_star), mat_mul_iv(P_star, mat_T_iv(F_mat))), Q_w),
            mat_mul_iv(P_star, mat_mul_iv(R_mat, P_star)),
        )
    )
    assert care_iv_res < mp.mpf("1e-75") and is_spd_sylvester_iv(P_star)

    eigs, V, W = herm.eigendecomp_3x3_hurwitz_iv(Fe)
    vw_err = max_abs_entry_iv(mat_sub_iv(mat_mul_iv(V, W), I3))
    assert vw_err < mp.mpf("1e-75")
    alpha_e = eigs[0]
    u0 = P_star[0][0]
    su0 = mp.iv.sqrt(u0)
    u_c = sum(c_vec[i] * sum(P_star[i][j] * c_vec[j] for j in range(3)) for i in range(3))
    su_c = mp.iv.sqrt(u_c)

    # Commitment horizon T_comm and the shorter horizon T0_3P_IV
    _, T_comm_mp, _ = ou2.solve_w5_mp()
    T_comm_iv = ou2.iv_wrap(T_comm_mp)
    assert iv_lo(T_comm_iv) > mp.mpf("7.5") and iv_hi(gauss.T0_3P_IV) < mp.mpf("4.25")

    # Open-loop stationary signal covariance Sigma_Z
    s00 = SIG_SQ_IV / (mp.iv.mpf("2") * A_IV)
    s01 = g1 * s00 / (A_IV + g1)
    s02 = g2 * s00 / (A_IV + g2)
    s12 = (g1 * s02 + g2 * s01) / (g1 + g2)
    Sigma_Z = [[s00, s01, s02], [s01, s01, s12], [s02, s12, s02]]
    lyap_Z_res = max_abs_entry_iv(
        mat_add_iv(mat_add_iv(mat_mul_iv(F_mat, Sigma_Z), mat_mul_iv(Sigma_Z, mat_T_iv(F_mat))), Q_w)
    )
    assert lyap_Z_res < mp.mpf("1e-75")
    tr_Sigma_Z = trace3_iv(Sigma_Z)
    cT_SZ_c = sum(c_vec[i] * sum(Sigma_Z[i][j] * c_vec[j] for j in range(3)) for i in range(3))

    # Gauss-odd R = 1.5 * sqrt(u0) properties
    R_iv = mp.iv.mpf("1.5") * su0
    gp = gauss.gaussodd_props_iv(R_iv, u0)
    psi_inf = gp["psi_inf"]
    lip_R = gp["lip"]
    phi_l2 = gp["phi_l2"]
    phi_l2_sq = gp["phi_l2_sq"]
    alpha_R = gp["alpha_R"]
    lip_psi_R = mp.iv.mpf("1.0")
    assert iv_hi(mp.iv.mpf("2") * mp.iv.exp(mp.iv.mpf("-1.5"))) < mp.mpf("1.0")

    # Exact washout Riccati-Bernoulli verifier for arbitrary L_off > 0
    FeT = mat_T_iv(Fe)
    W_o = solve_lyap_sym_3x3_via_eig_iv(eigs, V, W, R_mat)
    lyap_Wo_res = max_abs_entry_iv(mat_add_iv(mat_add_iv(mat_mul_iv(FeT, W_o), mat_mul_iv(W_o, Fe)), R_mat))
    assert lyap_Wo_res < mp.mpf("1e-75") and is_spd_sylvester_iv(W_o)
    P_star_inv = inv3_iv(P_star)
    D_0 = mat_sub_iv(P_star_inv, W_o)
    assert is_spd_sylvester_iv(D_0)
    true_D0_lyap_res = max_abs_entry_iv(
        mat_add_iv(
            mat_add_iv(mat_mul_iv(FeT, D_0), mat_mul_iv(D_0, Fe)),
            mat_mul_iv(P_star_inv, mat_mul_iv(Q_w, P_star_inv)),
        )
    )
    assert true_D0_lyap_res < mp.mpf("1e-73")
    diff_SZ_P = mat_sub_iv(Sigma_Z, P_star)
    assert is_spd_sylvester_iv(diff_SZ_P)
    diff_SZ_P_inv = inv3_iv(diff_SZ_P)

    def certify_washout_iv(L_off_iv):
        Et = expm_hurwitz_iv(eigs, V, W, L_off_iv)
        EtT = mat_T_iv(Et)
        Kt = mat_add_iv(D_0, mat_mul_iv(EtT, mat_mul_iv(W_o, Et)))
        Kt_inv = inv3_iv(Kt)
        P_dir = mat_sub_iv(P_star, mat_mul_iv(Et, mat_mul_iv(Kt_inv, EtT)))
        Phi_dir = mat_mul_iv(Et, mat_mul_iv(Kt_inv, P_star_inv))
        norm_Phi_F = frob_norm_iv(Phi_dir)
        lam_min_P_dir = ksm2.sym_eig_bounds_3x3_iv(P_dir)[0]
        assert iv_lo(lam_min_P_dir) > 0
        KL_dir_tower = (norm_Phi_F ** 2) * (mp.iv.mpf("4") * tr_Sigma_Z) / (mp.iv.mpf("2") * lam_min_P_dir)

        Ksz = mat_sub_iv(mat_add_iv(diff_SZ_P_inv, W_o), mat_mul_iv(EtT, mat_mul_iv(W_o, Et)))
        P_sz = mat_add_iv(P_star, mat_mul_iv(Et, mat_mul_iv(inv3_iv(Ksz), EtT)))
        kl_cov_raw = mp.iv.mpf("0.5") * (
            trace3_iv(mat_mul_iv(P_star_inv, P_sz)) - mp.iv.mpf("3") - mp.iv.log(det3_iv(P_sz) / det3_iv(P_star))
        )
        kl_cov = mp.iv.mpf([max(mp.mpf("0"), iv_lo(kl_cov_raw)), max(mp.mpf("0"), iv_hi(kl_cov_raw))])
        KL_tot_to_CARE = KL_dir_tower + kl_cov  # wait: triangle inequality on TV and Hellinger!
        TV_to_CARE = mp.iv.sqrt(KL_dir_tower / mp.iv.mpf("2")) + mp.iv.sqrt(kl_cov / mp.iv.mpf("2"))
        # Exact 2-step Hellinger-KL L^2 reset bound: pi_t^eps -> mu_L^{Sigma_Z} -> N(Zhat^0, P^*)
        hell_step1 = mp.iv.sqrt(
            mp.iv.mpf("2") * mp.iv.sqrt(mp.iv.mpf("12") * cT_SZ_c * cT_SZ_c) * mp.iv.sqrt(mp.iv.mpf("3")) * KL_dir_tower
        )
        hell_step2 = mp.iv.sqrt(mp.iv.mpf("4") * u_c * kl_cov)
        # Factor 2 for pi_t^eps vs pi_t^0 both passing through mu_L^{Sigma_Z} (actually pi_t^0 = N(Zhat^0, P^*) directly!)
        hell_L2_full = mp.iv.mpf("2") * hell_step1 + hell_step2
        return {
            "norm_Phi_dir_F": norm_Phi_F,
            "lam_min_P_dir": lam_min_P_dir,
            "KL_dirac_tower": KL_dir_tower,
            "kl_cov_gap": kl_cov,
            "TV_to_CARE": TV_to_CARE,
            "hellinger_reset_L2": hell_L2_full,
        }

    wash_22 = certify_washout_iv(mp.iv.mpf("22.0"))
    wash_26 = certify_washout_iv(mp.iv.mpf("26.0"))
    wash_34 = certify_washout_iv(mp.iv.mpf("34.0"))
    assert iv_hi(wash_22["hellinger_reset_L2"]) <= mp.mpf("4.12832e-14")

    print(f"  CARE iv_res = {mp.nstr(care_iv_res, 5)}   D_0 lyap_res = {mp.nstr(true_D0_lyap_res, 5)}")
    print(f"  T_comm = {fmt_iv(T_comm_iv, 14)}   T0_3P = {fmt_iv(gauss.T0_3P_IV, 14)}")
    print(f"  Washout L_off=22.0: hellinger_reset_L2 <= {mp.nstr(iv_hi(wash_22['hellinger_reset_L2']), 14)}")
    print(f"  Washout L_off=26.0: hellinger_reset_L2 <= {mp.nstr(iv_hi(wash_26['hellinger_reset_L2']), 14)}")
    print(f"  Washout L_off=34.0: hellinger_reset_L2 <= {mp.nstr(iv_hi(wash_34['hellinger_reset_L2']), 14)}")

    # =========================================================================
    # SECTION 2: Slope correction delta_s1_phi
    # =========================================================================
    print("\n--- SECTION 2: SLOPE CORRECTION delta_s1_phi (WEINSTEIN-ARONSZAJN) ---")
    E_mats = herm.expm_Fe_coeffs_iv(eigs, V, W)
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
    assert wa_err_max < mp.mpf("1e-75")
    zero_a = mp.iv.mpf("1") - sum(gam_modes[p] / (eigs[p] - A_IV) for p in range(3))
    assert iv_lo(zero_a) <= 0 <= iv_hi(zero_a) and iv_abs_hi(zero_a) < mp.mpf("1e-75")

    ker = gauss.build_3pole_kernels_iv(herm.V_HI_IV)
    vu, vv, vd = ker["vu"], ker["vv"], ker["vd"]
    p_e0 = [P_star[j][0] for j in range(3)]
    q_mode = [sum(c_vec[i] * E_mats[p][i][j] * p_e0[j] for i in range(3) for j in range(3)) for p in range(3)]
    Ke0_modes = [(q_mode[p] / (SIG_IV * su0), eigs[p]) for p in range(3)]
    Kee_modes = [(gam_modes[p], eigs[p]) for p in range(3)]

    gam1_p, gam1_n = convolve_causal_iv(KF_modes, ker["h1_pos"], ker["h1_neg"], add_id=True)
    gam2_p, gam2_n = convolve_causal_iv(KF_modes, ker["h2_pos"], ker["h2_neg"], add_id=True)

    norm_gam1_sq = (
        herm.exp_sum_int_0_inf(herm.exp_sum_pow(gam1_p, 2))
        + herm.exp_sum_int_0_inf(herm.exp_sum_pow(gam1_n, 2))
    )
    assert iv_abs_hi(norm_gam1_sq - mp.iv.mpf("1")) < mp.mpf("1e-74")

    # Verify exact single-pole Markov collapse on s >= 0
    lv_iv = mp.iv.sqrt(SIG_SQ_IV - mp.iv.mpf("2") * A_IV * herm.V_HI_IV) / SIG_IV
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
    assert non_a_pole_err < mp.mpf("1e-74")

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
            assert iv_lo(aa) > 0 and iv_lo(bb) > 0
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
        herm.exp_sum_int_0_inf(herm.exp_sum_mul(herm.exp_sum_pow(ker["beta_t_pos"], 3), ker["h1_pos"]))
        + herm.exp_sum_int_0_inf(herm.exp_sum_mul(herm.exp_sum_pow(ker["beta_t_neg"], 3), ker["h1_neg"]))
    )
    lhs_k1_chk = mp.iv.mpf("24") * (
        es2_int(build_fg_n(3, g1s_1, k0_12, ke_12, d1, bt1))
        + es2_int(build_fg_n(3, g1s_2, k0_12, ke_12, d2, bt2))
        + es2_int(build_fg_n(3, g1s_3, k0_3, ke_3, d3, bt3))
    )
    wa_k1_id_err = iv_abs_hi(lhs_k1_chk - E_He4_Sfg3_iv)
    assert wa_k1_id_err < mp.mpf("1e-70")

    c15_exact_iv = -(
        es2_int(build_fg_n(5, g2s_1, k0_12, ke_12, d1, bt1))
        + es2_int(build_fg_n(5, g2s_2, k0_12, ke_12, d2, bt2))
        + es2_int(build_fg_n(5, g2s_3, k0_3, ke_3, d3, bt3))
    )
    E_He6_Sfg5_iv = mp.iv.mpf("720") * (
        herm.exp_sum_int_0_inf(herm.exp_sum_mul(herm.exp_sum_pow(ker["beta_t_pos"], 5), ker["h1_pos"]))
        + herm.exp_sum_int_0_inf(herm.exp_sum_mul(herm.exp_sum_pow(ker["beta_t_neg"], 5), ker["h1_neg"]))
    )
    lhs_k2_chk = mp.iv.mpf("720") * (
        es2_int(build_fg_n(5, g1s_1, k0_12, ke_12, d1, bt1))
        + es2_int(build_fg_n(5, g1s_2, k0_12, ke_12, d2, bt2))
        + es2_int(build_fg_n(5, g1s_3, k0_3, ke_3, d3, bt3))
    )
    wa_k2_id_err = iv_abs_hi(lhs_k2_chk - E_He6_Sfg5_iv)
    assert wa_k2_id_err < mp.mpf("1e-68")

    # Check that three shortcuts are not available for the k = 2..24 Lipschitz box envelope:
    #   (D-1) sup_{w>=0} e^{+alpha_e * w} |gam1_n(w)| = 2.90430 > ||gam1_n||_inf = 1.12146 (2.5897x violation!)
    #   (D-2) ||gam1_n||_{L^1} = 1.06465 > ||Ke0||_{L^1} = 0.70191 and > ||Kee||_{L^1} = 0.94295
    #   (D-3) on R_1 the factor is |e^{-a*v} - e_1(v)|, not |1 - e_1(v)|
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
                assert iv_lo(rs) >= 0, f"Negative shifted decay rate: {fmt_iv(rs, 10)}"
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

    def exact_L1_norm_iv(terms, L_int=mp.iv.mpf("10.0"), N_int=800):
        h_s = L_int / N_int
        acc_lo = mp.iv.mpf("0")
        acc_hi = mp.iv.mpf("0")
        for idx in range(N_int):
            xa = mp.iv.mpf(idx) * h_s
            xb = mp.iv.mpf(idx + 1) * h_s
            xm = (mp.iv.mpf(idx) + mp.iv.mpf("0.5")) * h_s
            xbox = mp.iv.mpf([iv_lo(xa), iv_hi(xb)])
            val_mid = sum(c * mp.iv.exp(-r * xm) for c, r in terms)
            dval_box = sum((-c * r) * mp.iv.exp(-r * xbox) for c, r in terms)
            val = val_mid + dval_box * (xbox - xm)
            if iv_lo(val) > 0:
                abs_lo = mp.iv.mpf(iv_lo(val))
            elif iv_hi(val) < 0:
                abs_lo = mp.iv.mpf(-iv_hi(val))
            else:
                abs_lo = mp.iv.mpf("0")
            acc_lo += abs_lo * h_s
            acc_hi += mp.iv.mpf(iv_abs_hi(val)) * h_s
        tail_hi = sum(mp.iv.mpf(iv_abs_hi(c)) * mp.iv.exp(-r * L_int) / r for c, r in terms)
        return iv_lo(acc_lo), iv_hi(acc_hi + tail_hi)

    _, g1n_sup_plain = sup_1d_weighted_iv(gam1_n, mp.iv.mpf("0"))
    g1n_sup_weighted_lb, g1n_sup_weighted_ub = sup_1d_weighted_iv(gam1_n, alpha_e)
    gam1n_sup_ratio = iv_lo(mp.iv.mpf(g1n_sup_weighted_lb) / mp.iv.mpf(g1n_sup_plain))
    assert gam1n_sup_ratio > mp.mpf("2.58"), (
        f"Expected >2.58x violation, got {gam1n_sup_ratio} (lb={g1n_sup_weighted_lb}, plain={g1n_sup_plain})"
    )

    g1n_L1_true_lb, g1n_L1_true_ub = exact_L1_norm_iv(gam1_n)
    k0_L1_iv = sum(mp.iv.mpf(iv_abs_hi(c)) / r for c, r in Ke0_modes)
    ke_L1_iv = sum(mp.iv.mpf(iv_abs_hi(c)) / r for c, r in Kee_modes)
    k0_L1_hi = iv_hi(k0_L1_iv)
    ke_L1_hi = iv_hi(ke_L1_iv)
    assert g1n_L1_true_lb > k0_L1_hi and g1n_L1_true_lb > ke_L1_hi

    # k = 3..24 envelope using Moore's centered 2D mean-value interval-box inclusion
    # F(um, vm) + dF/du(ub, vm)*(ub - um) + dF/dv(ub, vb)*(vb - vm) on R_2 and R_3 + the R_1 bound,
    # accumulated completely in outward-rounded mpmath.iv:
    v_xi = herm.exp_sum_int_0_inf(herm.exp_sum_pow(Ke0_modes, 2))
    sqrt_v_xi = mp.iv.sqrt(v_xi)
    svxi_hi = iv_hi(sqrt_v_xi)
    c1a_abs_iv = mp.iv.mpf(iv_abs_hi(c1a_exact))
    c2a_abs_iv = mp.iv.mpf(iv_abs_hi(c2a_exact))
    c1a_abs_hi = iv_hi(c1a_abs_iv)

    # R1 1D centered mean-value interval-box bounds on f1(v) and |e^{-a*v} - e1(v)|:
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
    assert iv_hi(b1_env_iv) < svxi_hi  # ensures e^{-a*u} factor stays valid in I_R1_2!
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
            # R2 box (mean-value interval inclusion)
            g2uv_iv = g2_uv_table[s_ij]
            b2_iv = mp.iv.mpf(min(iv_abs_hi(eval_bt_R2_fast(tab_k0, i, j, g1_uv_mvt)), svxi_hi))
            d2_iv = mp.iv.mpf(iv_abs_hi(g1u_mvt[i] - eval_bt_R2_fast(tab_ke, i, j, g1_uv_mvt)))
            w_r2_iv = area_box_iv * g2uv_iv
            r23_repaired_panels_iv.append((b2_iv, w_r2_iv * k0v_boxes_iv[j] * d2_iv, w_r2_iv * kev_boxes_iv[j]))
            # R3 box (mean-value interval inclusion)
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

    M13_iv = gauss.M_jk_gen_iv(1, 3, vu, vv, vd, R=10, n_panels=800)
    M15_iv = gauss.M_jk_gen_iv(1, 5, vu, vv, vd, R=10, n_panels=800)
    m_gen_ratio_iv = mp.iv.mpf("1") / mp.iv.sqrt(mp.iv.mpf("2") * mp.iv.pi)

    ds1_k1_exact_iv = C_IV * (gp["a_coeff"](1) / mp.iv.sqrt(mp.iv.mpf("6"))) * M13_iv * c13_exact_iv
    ds1_k2_exact_iv = C_IV * (gp["a_coeff"](2) / mp.iv.sqrt(mp.iv.mpf("120"))) * M15_iv * c15_exact_iv
    # Sanity self-check: exact closed-form k=2 magnitude strictly enclosed by the 2D MVT envelope at k=2!
    ds1_k2_env_chk_iv = C_IV * mp.iv.mpf(iv_abs_hi(gp["a_coeff"](2))) * m_gen_ratio_iv * c1n_repaired_ub_iv(2)
    assert iv_abs_hi(ds1_k2_exact_iv) <= iv_hi(ds1_k2_env_chk_iv)

    ds1_k3_to_24_rep_iv = mp.iv.mpf("0")
    for k in range(3, 25):
        ds1_k3_to_24_rep_iv += C_IV * mp.iv.mpf(iv_abs_hi(gp["a_coeff"](k))) * m_gen_ratio_iv * c1n_repaired_ub_iv(k)
    ds1_k3_to_24_rep = iv_hi(ds1_k3_to_24_rep_iv)

    K_geo = 25
    W1_tot_iv = I_R1_1_iv + sum(w1h for _, w1h, _ in r23_repaired_panels_iv) + I_ext_1_iv
    W2_tot_iv = I_R1_2_iv + sum(w2h for _, _, w2h in r23_repaired_panels_iv) + I_ext_2_iv
    xi_geo_iv = gp["q"] * v_xi
    assert iv_hi(xi_geo_iv) < mp.mpf("1")
    geom_tail_25_iv = mp.iv.mpf("4") * mp.iv.mpf((K_geo + 1) ** 2) * (xi_geo_iv ** K_geo) / ((mp.iv.mpf("1") - xi_geo_iv) ** 3)
    ds1_kge25_rep_iv = C_IV * gp["pref"] * m_gen_ratio_iv * (mp.iv.mpf("4") * W1_tot_iv + mp.iv.mpf("2") * W2_tot_iv * sqrt_v_xi) * geom_tail_25_iv
    ds1_kge25_rep = iv_hi(ds1_kge25_rep_iv)

    delta_kge3_rep = iv_hi(ds1_k3_to_24_rep_iv + ds1_kge25_rep_iv)
    delta_s1_phi_repaired_iv = ds1_k1_exact_iv + ds1_k2_exact_iv + mp.iv.mpf([-delta_kge3_rep, delta_kge3_rep])
    s1_ref_iv = mp.iv.mpf(chaos_json["reference_bounds"]["s1_hi"])
    s1_certified_repaired_iv = s1_ref_iv + delta_s1_phi_repaired_iv
    assert iv_hi(s1_certified_repaired_iv) < 0

    print(f"  WA 3-pole resolvent max err = {mp.nstr(wa_err_max, 5)}   Markov s>=0 pole cancellation err = {mp.nstr(non_a_pole_err, 5)}")
    print(f"  Exact k=1 WA identity err = {mp.nstr(wa_k1_id_err, 5)}   Exact k=2 WA identity err = {mp.nstr(wa_k2_id_err, 5)}")
    print(f"  [check 1] sup_w e^(ae*w)|gam1_n(w)| / ||gam1_n||_inf >= {mp.nstr(gam1n_sup_ratio, 7)}x (> 1, so L_bt2_v*e_u is not a bound)")
    print(f"  [check 2] ||gam1_n||_L1 >= {mp.nstr(g1n_L1_true_lb, 7)} > ||Ke0||_L1 = {mp.nstr(k0_L1_hi, 7)} (so L_bt3_v needs the norm of gam1_n)")
    print(f"  delta_s1_phi (exact k=1,2 + direct 2D iv-box k=3..24 + k>=25 tail):")
    print(f"    ds1_k1_exact = {fmt_iv(ds1_k1_exact_iv, 12)}")
    print(f"    ds1_k2_exact = {fmt_iv(ds1_k2_exact_iv, 12)}   (envelope in the earlier record <= {earlier_json['open_surgical_1_closure']['delta_s1_phi_abs_ub_components']['k2_H5']})")
    print(f"    k=3..24 direct 2D iv-box <= {mp.nstr(ds1_k3_to_24_rep, 10)}   k>=25 geom <= {mp.nstr(ds1_kge25_rep, 10)}")
    print(f"    TOTAL |ds1_phi| <= {mp.nstr(iv_abs_hi(delta_s1_phi_repaired_iv), 10)}   s1_certified_repaired = {fmt_iv(s1_certified_repaired_iv, 14)} < 0!")

    # =========================================================================
    # SECTION 3: Stage-2 constants and comparison with the earlier bound
    #            Operating Band [3e-10, 3e-9] at L_off = 22.0
    # =========================================================================
    print("\n--- SECTION 3: STAGE-2 CONSTANTS AND THE EARLIER OPERATING BAND ---")

    def exact_expm_L2_sq_iv(eigs_m, E_list):
        acc = mp.iv.mpf("0")
        for i in range(3):
            for j in range(3):
                for p in range(3):
                    for q in range(3):
                        acc += E_list[p][i][j] * E_list[q][i][j] / (eigs_m[p] + eigs_m[q])
        return acc

    M_Fe_int_sq = exact_expm_L2_sq_iv(eigs, E_mats)
    eigs_F = [A_IV, g1, g2]
    V_F = [
        [mp.iv.mpf("1"), mp.iv.mpf("0"), mp.iv.mpf("0")],
        [g1 / (g1 - A_IV), mp.iv.mpf("1"), mp.iv.mpf("0")],
        [g2 / (g2 - A_IV), mp.iv.mpf("0"), mp.iv.mpf("1")],
    ]
    W_F = inv3_iv(V_F)
    E_F_mats = herm.expm_Fe_coeffs_iv(eigs_F, V_F, W_F)
    M_F_int_2 = mp.iv.sqrt(exact_expm_L2_sq_iv(eigs_F, E_F_mats))
    M_F_int_1_ub = sum(frob_norm_iv(E_F_mats[p]) / eigs_F[p] for p in range(3))

    dR1 = [[alpha_R * (c_vec[i] * e1[j] + e1[i] * c_vec[j]) / SIG_SQ_IV for j in range(3)] for i in range(3)]
    dR2 = [[alpha_R * alpha_R * e1[i] * e1[j] / SIG_SQ_IV for j in range(3)] for i in range(3)]
    frob_Pstar = frob_norm_iv(P_star)
    frob_R0 = frob_norm_iv(R_mat)
    frob_dR1 = frob_norm_iv(dR1)
    frob_dR2 = frob_norm_iv(dR2)
    frob_P_dR1_P = frob_norm_iv(mat_mul_iv(P_star, mat_mul_iv(dR1, P_star)))

    C_P1 = M_Fe_int_sq * frob_P_dR1_P
    eps_boot = mp.iv.mpf("1e-6")
    G0_base = frob_Pstar * frob_Pstar * frob_dR2 + mp.iv.mpf("2") * C_P1 * frob_dR1 * frob_Pstar + C_P1 * C_P1 * frob_R0
    C_EP = mp.iv.mpf("2") * M_Fe_int_sq * G0_base
    # Riccati bootstrap including the eps_boot * (C_P1 + eps_boot*C_EP)^2 * frob_dR1 term:
    P_kb_norm_boot = frob_Pstar + eps_boot * C_P1 + eps_boot * eps_boot * C_EP
    D1_norm_boot = C_P1 + eps_boot * C_EP
    G_boot_repaired = (
        P_kb_norm_boot * P_kb_norm_boot * frob_dR2
        + mp.iv.mpf("2") * D1_norm_boot * frob_dR1 * frob_Pstar
        + eps_boot * D1_norm_boot * D1_norm_boot * frob_dR1
        + D1_norm_boot * D1_norm_boot * frob_R0
    )
    assert iv_hi(M_Fe_int_sq * G_boot_repaired) < iv_lo(C_EP)

    C_L1 = (C_P1 * c_norm + frob_Pstar * alpha_R) / SIG_SQ_IV
    C_EL = (C_EP * c_norm + C_P1 * alpha_R + eps_boot * C_EP * alpha_R) / SIG_SQ_IV
    # Exact Q-invisible Stage-1 filter O(eps^2) remainder WITH c_norm via Ito isometry on dQ_s = sigma * dI_s^eps:
    C_r_lin_exact_ito = c_norm * SIG_IV * C_EL * M_F_int_2

    # [correction A]: exact Weinstein-Aronszajn canonical-Q amplification factor 1 + ||K_F||_{L^1} = 7.003555816x!
    KF_L1_ub = sum(mp.iv.mpf(iv_abs_hi(ck)) / rk for ck, rk in KF_modes)
    WA_amp_Q = mp.iv.mpf("1") + KF_L1_ub
    assert iv_lo(WA_amp_Q) > mp.mpf("7.003")

    L_on = mp.iv.mpf("44.0")
    Tw = mp.iv.mpf("3.5")
    Q_max_psi = (psi_inf * psi_inf * L_on) / SIG_SQ_IV
    K_fb_pinsker_Lon = (psi_inf * psi_inf * mp.iv.sqrt(L_on)) / SIG_IV
    K_fb_pinsker_short = (psi_inf * psi_inf * mp.iv.sqrt(Tw)) / SIG_IV
    kfb_underest_ratio = K_fb_pinsker_Lon / K_fb_pinsker_short

    # [correction B]: replace the constant 0.35 and the Gaussian 8th-moment factor by
    # exact Conditional-Stein + Lyapunov + DDS bounds:
    pi_mode = [sum(E_mats[p][0][j] * P_star[j][0] for j in range(3)) for p in range(3)]
    ell_mode = [sum(E_mats[p][0][j] * L_gain[j] for j in range(3)) for p in range(3)]
    ke0_0_L2 = mp.iv.sqrt(herm.exp_sum_int_0_inf(herm.exp_sum_pow([(pi_mode[p] / su0, eigs[p]) for p in range(3)], 2)))
    kee_0_L1 = mp.iv.mpf(sum(iv_abs_hi(ell_mode[p]) / iv_lo(eigs[p]) for p in range(3)))
    dotZ0_uncent_psi_L2 = kee_0_L1 * psi_inf + su0 * ke0_0_L2 * lip_psi_R
    dotZ_c_uncent_psi_L2 = mp.iv.mpf(ke_L1_hi) * psi_inf + su0 * sqrt_v_xi * lip_psi_R
    # Also include Stage-1 KB shift ||Zhat_{t,0}^{KB,eps} - Zhat_{t,0}^0||_L2 / eps <= (C_L1 + eps_boot*C_EL) * sigma * M_F_int_2
    dotZ0_KB_L2 = (C_L1 + eps_boot * C_EL) * SIG_IV * M_F_int_2
    dotZ0_total_uncent_L2 = dotZ0_uncent_psi_L2 + dotZ0_KB_L2

    # Non-Gaussian L^8(P_0) and L^{40}(P_0) bounds on phi_t^Q(w) = -((I + K_F*) g^Q(w))_t:
    phiR_L8 = psi_inf + gauss_2m_root_iv(4, u0) * alpha_R
    gQ_L8 = ke_L1_iv * phiR_L8 + dds_moment_2m_root_iv(4, u0 * v_xi * lip_R * lip_R)
    phiQ_L8 = WA_amp_Q * gQ_L8
    dx_surr_L8_per_eps = phiR_L8 + phiQ_L8

    phiR_L40 = psi_inf + gauss_2m_root_iv(20, u0) * alpha_R
    gQ_L40 = ke_L1_iv * phiR_L40 + dds_moment_2m_root_iv(20, u0 * v_xi * lip_R * lip_R)
    phiQ_L40 = WA_amp_Q * gQ_L40

    # [correction C]: exact Kallianpur-Striebel conditional-mean mixed cross-derivative C_mix_KS_uncent:
    #   g'(theta_1) = Cov_{pi}(Y~, D_t) + kappa_3^{pi}(Y~, B_t(theta_1), l'_{lin}(theta_1))
    u_ce_boot = u_c + (eps_boot * C_P1 + eps_boot * eps_boot * C_EP) * ((c_norm + eps_boot * alpha_R) ** 2) + mp.iv.mpf("2") * eps_boot * alpha_R * frob_Pstar * c_norm + eps_boot * eps_boot * alpha_R * alpha_R * frob_Pstar
    nov_mix_outer = mp.iv.exp(mp.iv.mpf("2") * eps_boot * eps_boot * Q_max_psi)
    Y8_mix = gauss_2m_root_iv(4, u_ce_boot)
    D4_mix = alpha_R * psi_inf * L_on * gauss_2m_root_iv(2, s00) / SIG_SQ_IV
    B8_mix = dds_moment_2m_root_iv(4, Q_max_psi) + eps_boot * alpha_R * psi_inf * L_on * gauss_2m_root_iv(4, s00) / SIG_SQ_IV
    Llin8_mix = alpha_R * mp.iv.sqrt(mp.iv.mpf("28") * L_on) * gauss_2m_root_iv(4, s00) / SIG_IV
    C_mix_KS_uncent = nov_mix_outer * (mp.iv.mpf("2") * Y8_mix * D4_mix + mp.iv.mpf("4") * Y8_mix * B8_mix * Llin8_mix)

    # [correction E(a)]: exact nonlinear KS shortfall bound (covering both
    #   T_comm = 7.50668 and T0_3P = 4.24932, including |mu_x(eps) - mu_x(0)|!):
    #   1) 3D Stage-1 + Stage-2 + Truncation-Gronwall bound on ||Zhat_t^{KS,eps}(Q) - Zhat_t^0(Q)||_{L^2(P^eps)} / eps
    #      at eps <= eps_boot = 1e-6:
    L0_norm = vec_norm2_iv(L_gain)
    M_Fe_L0_L1_ub = sum(vec_norm2_iv([sum(E_mats[p][i][j] * L_gain[j] for j in range(3)) for i in range(3)]) / eigs[p] for p in range(3))
    lie_boot = mp.iv.log(mp.iv.mpf("1") / eps_boot)
    lam_0_sf = mp.iv.mpf("0.45") / s00
    lam_h_sf = mp.iv.mpf("0.45") / cT_SZ_c
    mgf_chi2_sf = mp.iv.sqrt(mp.iv.mpf("10"))
    M0_boot = (mp.iv.log(mgf_chi2_sf) + mp.iv.mpf("16") * lie_boot) / lam_0_sf
    Mh_boot = (mp.iv.log(mgf_chi2_sf) + mp.iv.mpf("16") * lie_boot) / lam_h_sf
    G_boot_16 = mp.iv.mpf("12") * (eps_boot * eps_boot) * (lip_psi_R * lip_psi_R) * M0_boot * (
        L_on / SIG_SQ_IV + Mh_boot * L_on * L_on / (SIG_SQ_IV * SIG_SQ_IV)
    )
    # 3D uncentered KS mean-value bound under P^{(xi)} + 3D Truncation-Gronwall shift P^eps - P^{(xi)}:
    Delta_uncent_3D_xi_per_eps = (
        mp.iv.exp(mp.iv.mpf("0.75") * eps_boot * eps_boot * Q_max_psi)
        * mp.iv.sqrt(mp.iv.mpf("3") * P_kb_norm_boot)
        * (dds_moment_2m_root_iv(2, Q_max_psi) + eps_boot * Q_max_psi)
    )
    Delta_uncent_3D_tg_per_eps = (
        mp.iv.sqrt(G_boot_16 * (tr_Sigma_Z / s00)) * mp.iv.exp(G_boot_16 / mp.iv.mpf("2")) * dotZ0_total_uncent_L2
        + mp.iv.sqrt(mp.iv.mpf("4") * mp.iv.sqrt(mp.iv.mpf("6")) * tr_Sigma_Z) * (eps_boot ** 3)
    )
    Delta_uncent_3D_per_eps = Delta_uncent_3D_xi_per_eps + Delta_uncent_3D_tg_per_eps
    L_eps_norm_boot = L0_norm + eps_boot * C_L1 + eps_boot * eps_boot * C_EL
    c_eps_norm_boot = c_norm + eps_boot * alpha_R
    Delta_KS_3D_per_eps = (
        dotZ0_KB_L2
        + Delta_uncent_3D_per_eps
        + M_F_int_1_ub * L_eps_norm_boot * (c_eps_norm_boot * Delta_uncent_3D_per_eps + psi_inf)
    )
    Delta_KS_c_per_eps = c_norm * Delta_KS_3D_per_eps
    #   2) Couple P^eps with stationary e_s^0(B,W) ~ N(0, P^*) on the same Brownian motions (B, W):
    #      delta_t^0 := (Z_t - Zhat_t^0(Q^eps)) - e_t^0(B,W),  e_t^eps = e_t^0(B,W) + delta_t^0 - Delta_t^{KS,Q}.
    #      ||delta_t^0||_L2 <= ||e^{Fe .} L0||_L1 * (||c^T Delta^{KS,Q}||_L2 + eps * ||phi~_R||_L2),
    #      with ||phi~_R||_L2 <= phi_l2 + lip_R * (||delta_t^0||_L2 + ||Delta_t^{KS,Q}||_L2).
    small_gain_sf_denom = mp.iv.mpf("1") - eps_boot * M_Fe_L0_L1_ub * lip_R
    assert iv_lo(small_gain_sf_denom) > mp.mpf("0.99")
    delta0_3D_per_eps = M_Fe_L0_L1_ub * (Delta_KS_c_per_eps + phi_l2 + eps_boot * lip_R * Delta_KS_3D_per_eps) / small_gain_sf_denom
    ediff_3D_per_eps = delta0_3D_per_eps + Delta_KS_3D_per_eps
    phi_tilde_L2_boot = phi_l2 + eps_boot * lip_R * ediff_3D_per_eps
    #   3) Conditional orthogonality E^eps[e_s^eps U^T] = 0 (U in F_s^Q) + Hermite orthogonality E[e_s^0 phi_R(e_{s,0}^0)] = 0:
    e0_xi_cov_per_eps2 = (
        ediff_3D_per_eps * Delta_KS_c_per_eps
        + frob_Pstar * lip_R * ediff_3D_per_eps
        + ediff_3D_per_eps * (psi_inf + alpha_R * mp.iv.sqrt(s00))
    )
    C_P_KS_shift = (
        mp.iv.mpf("2") * M_Fe_int_sq * L0_norm * e0_xi_cov_per_eps2
        + delta0_3D_per_eps * delta0_3D_per_eps
        + Delta_KS_3D_per_eps * Delta_KS_3D_per_eps
    )
    e_phi_shift_per_eps = (
        frob_Pstar * lip_R * ediff_3D_per_eps
        + ediff_3D_per_eps * (phi_l2 + lip_R * eps_boot * ediff_3D_per_eps)
    )
    # Use min(T0_3P_IV, T_comm_iv) = T0_3P_IV on x_sq denominator so C_sf_KS_true covers BOTH horizons:
    T_sf_denom = gauss.T0_3P_IV
    assert iv_hi(T_sf_denom) < iv_lo(T_comm_iv)
    C_sf_KS_true = (
        c_norm * C_P_KS_shift
        + e_phi_shift_per_eps
        + (c_norm * c_norm * C_P_KS_shift + mp.iv.mpf("2") * c_norm * e_phi_shift_per_eps + phi_tilde_L2_boot * phi_tilde_L2_boot)
        / (mp.iv.mpf("2") * T_sf_denom)
    )

    M32_P0 = dds_moment_2m_root_iv(16, Q_max_psi)

    def eval_CR2_stage2_psi_iv(ev):
        c_eps_n = c_norm + ev * alpha_R
        u_ce = u_c + (ev * C_P1 + ev * ev * C_EP) * c_eps_n * c_eps_n + mp.iv.mpf("2") * ev * alpha_R * frob_Pstar * c_norm + ev * ev * alpha_R * alpha_R * frob_Pstar
        Y8_kb = gauss_2m_root_iv(4, u_ce)
        Y16_kb = gauss_2m_root_iv(8, u_ce)
        e2Q = ev * ev * Q_max_psi
        K_outer = mp.iv.exp(mp.iv.mpf("9") / mp.iv.mpf("8") * e2Q)
        K_in_Y4 = mp.iv.exp(mp.iv.mpf("1") / mp.iv.mpf("8") * e2Q)
        K_in_Y8 = mp.iv.exp(mp.iv.mpf("1") / mp.iv.mpf("16") * e2Q)
        K_in_B16_sq = mp.iv.exp(mp.iv.mpf("1") / mp.iv.mpf("16") * e2Q)
        term1 = mp.iv.mpf("0.25") * Q_max_psi * Y8_kb * K_in_Y4
        B32 = M32_P0 + ev * Q_max_psi
        term2 = mp.iv.mpf("2") * Y16_kb * K_in_Y8 * (B32 * B32) * K_in_B16_sq
        return (term1 + term2) * K_outer

    # Assemble complete canonical-Q r2_total(ev, wash_rec) with ALL pieces (1)-(4):
    lam_0 = mp.iv.mpf("0.45") / s00
    lam_h = mp.iv.mpf("0.45") / cT_SZ_c
    mgf_chi2 = mp.iv.sqrt(mp.iv.mpf("10"))
    tail_O4_coeff_c = mp.iv.sqrt(mp.iv.mpf("4") * mp.iv.sqrt(mp.iv.mpf("6")) * cT_SZ_c)
    b2_nov_psi = (mp.iv.mpf("2") * psi_inf) ** 2

    A_quad = (vu - vv) / (mp.iv.mpf("2") * vu * vv)
    Delta_0 = mp.iv.mpf("0.5") * mp.iv.log(vu / vv)
    eta_max_level = min(mp.mpf("1") / mp.mpf("3"), iv_lo(Delta_0) / mp.mpf("4"))
    C_level = mp.iv.mpf("8") / (
        mp.iv.sqrt(mp.iv.mpf("2") * mp.iv.pi * vu * A_quad)
        * (mp.iv.sqrt(Delta_0) + mp.iv.sqrt(Delta_0 / mp.iv.mpf("2")))
    )
    c_l4_cross_pref = (
        C_IV
        * ((mp.iv.mpf("1.5") ** mp.iv.mpf("0.4")) + ((mp.iv.mpf("2") / mp.iv.mpf("3")) ** mp.iv.mpf("0.6")))
        * (C_level ** mp.iv.mpf("0.6"))
    )

    def eval_repaired_r2_and_window_iv(ev, wash_rec, T_half_iv):
        lie = mp.iv.log(mp.iv.mpf("1") / ev)
        M0 = (mp.iv.log(mgf_chi2) + mp.iv.mpf("16") * lie) / lam_0
        Mh = (mp.iv.log(mgf_chi2) + mp.iv.mpf("16") * lie) / lam_h
        G_exp_16 = mp.iv.mpf("12") * (ev * ev) * (lip_psi_R * lip_psi_R) * M0 * (
            L_on / SIG_SQ_IV + Mh * L_on * L_on / (SIG_SQ_IV * SIG_SQ_IV)
        )
        exp_G_16 = mp.iv.exp(G_exp_16)
        G_exp_c_16 = G_exp_16 * (cT_SZ_c / s00)
        inhom_forcing = mp.iv.sqrt(G_exp_c_16) * mp.iv.exp(G_exp_16 / mp.iv.mpf("2")) * dotZ0_total_uncent_L2 * ev
        tail_O4 = tail_O4_coeff_c * (ev ** 4)

        cr2_stage2 = eval_CR2_stage2_psi_iv(ev)
        r2_uncent = (
            cr2_stage2 * exp_G_16 * (ev * ev)
            + inhom_forcing
            + tail_O4
            + C_mix_KS_uncent * (ev * ev)
            + wash_rec["hellinger_reset_L2"] * mp.iv.exp(G_exp_16 / mp.iv.mpf("2"))
        )
        # Gain-perturbation cross-terms + Lipschitz policy shift + self-centering K_fb on [0, L_on]:
        gain_cross_L2 = (
            (alpha_R + M_F_int_1_ub * (c_norm * C_L1 + L0_norm * alpha_R + mp.iv.mpf("2") * ev * c_norm * C_EL))
            * dotZ_c_uncent_psi_L2
            * (ev * ev)
        )
        lip_policy_shift = lip_R * ediff_3D_per_eps * (ev * ev)
        pi_psi_self_center = (lip_psi_R * dotZ0_uncent_psi_L2 + K_fb_pinsker_Lon) * (ev * ev) + mp.iv.mpf("2") * psi_inf * ev * wash_rec["TV_to_CARE"]
        # Exact clipping remainder ||eps * (phi_s^Q - clip_{M}(phi_s^Q))||_{L^2(P^eps)} for M = eps^{-1/2}:
        #   1) |x - clip_M(x)| <= |x|^5 / M^4 ==> ||phi^Q - clip_M(phi^Q)||_{L^8(P_0)} <= ||phi^Q||_{L^40(P_0)}^5 * eps^2.
        #   2) Exact two-stage P_0 -> P_{KB,eps} -> P^eps Cauchy-Schwarz transfer from L^8(P_0) to L^2(P^eps):
        u0_max_ev = u0 + ev * C_P1 + ev * ev * C_EP
        arg_kb_Lon = mp.iv.mpf("6") * L_on * (ev * ev) * (alpha_R * alpha_R / SIG_SQ_IV) * u0_max_ev
        assert iv_hi(arg_kb_Lon) < mp.mpf("0.5")
        K_P0_to_Peps_L2 = mp.iv.exp(mp.iv.mpf("0.5") * ev * ev * Q_max_psi) * (
            (mp.iv.mpf("1") - arg_kb_Lon) ** mp.iv.mpf("-0.0625")
        )
        clip_rem_L2 = K_P0_to_Peps_L2 * (phiQ_L40 ** 5) * (ev ** 3)

        r2_Q_total = (
            C_r_lin_exact_ito * (ev * ev)
            + WA_amp_Q * r2_uncent
            + gain_cross_L2
            + lip_policy_shift
            + WA_amp_Q * pi_psi_self_center
            + clip_rem_L2
        )

        pin_fac = C_IV * mp.iv.sqrt(T_half_iv / (mp.iv.mpf("2") * SIG_SQ_IV))
        term_pinsker = pin_fac * r2_Q_total

        # Clipped first-order surrogate Novikov E_0[L_surr^8]^{1/2} on [-T_half, T_half]:
        #   Delta x_s^{surr} = eps*w(s)*psi_R(e_{s,0}^0) + eps*clip_{eps^{-1/2}}(phi_s^Q) - eps*w(s)*alpha_R*e_{s,0}^0
        #   Split into bounded part (|.| <= eps*psi_inf + eps^{1/2}) and exact P_0 Gaussian -eps*w*alpha_R*e_{s,0}^0 (Var = u0)!
        b_surr_inf = ev * psi_inf + mp.iv.sqrt(ev)
        nov_bdd_L8_sqrt = mp.iv.exp((mp.iv.mpf("28") * T_half_iv / SIG_SQ_IV) * (b_surr_inf * b_surr_inf))
        lam_lin_L8 = mp.iv.mpf("112") * (alpha_R * alpha_R / SIG_SQ_IV) * (ev * ev)
        arg_lin_L8 = mp.iv.mpf("4") * T_half_iv * lam_lin_L8 * u0
        assert iv_hi(arg_lin_L8) < mp.mpf("0.5")
        nov_lin_L8_sqrt = (mp.iv.mpf("1") - arg_lin_L8) ** mp.iv.mpf("-0.25")
        nov_L8_surr_sqrt = nov_bdd_L8_sqrt * nov_lin_L8_sqrt

        dx_surr_L2 = (phi_l2 + WA_amp_Q * (mp.iv.mpf(ke_L1_hi) * phi_l2 + su0 * sqrt_v_xi * lip_R)) * ev
        dx_surr_L8 = dx_surr_L8_per_eps * ev
        term_kl_direct = C_IV * (T_half_iv / SIG_SQ_IV) * (dx_surr_L2 * dx_surr_L2)

        mu4_surr = (
            mp.iv.mpf("72")
            * T_half_iv
            * (mp.iv.mpf("2") * T_half_iv)
            * nov_L8_surr_sqrt
            * ((dx_surr_L8 ** 4) / (SIG_SQ_IV * SIG_SQ_IV))
        )
        eta_opt_L4 = ((mp.iv.mpf("3") * mu4_surr) / (mp.iv.mpf("2") * C_level)) ** mp.iv.mpf("0.2")
        assert iv_hi(eta_opt_L4) <= eta_max_level
        term_cross_L4 = c_l4_cross_pref * (mu4_surr ** mp.iv.mpf("0.4"))
        term_sf_ks = C_sf_KS_true * (ev * ev) + mp.iv.mpf("2") * c_norm * wash_rec["hellinger_reset_L2"]

        return {
            "r2_uncent": r2_uncent,
            "r2_Q_total": r2_Q_total,
            "term_pinsker": term_pinsker,
            "term_kl_direct": term_kl_direct,
            "term_cross_L4": term_cross_L4,
            "term_sf_ks": term_sf_ks,
            "nov_L8_surr_sqrt": nov_L8_surr_sqrt,
        }

    # Test 1: the earlier operating band [3e-10, 3e-9] at L_off = 22.0
    w_bar_22 = mp.iv.mpf("42") / mp.iv.mpf("66")
    e_tail_factor_35 = mp.iv.exp(-mp.iv.mpf("2") * alpha_e * Tw) / alpha_e
    band_comparison = {}
    print(f"  [correction A]: canonical-Q WA amplification 1 + ||K_F||_L1 = {fmt_iv(WA_amp_Q, 12)} (missing from the earlier stage-2 bound)")
    print(f"                   K_fb_pinsker(L_on=44) / K_fb_pinsker(Tw=3.5) = {mp.nstr(iv_lo(kfb_underest_ratio), 8)}x")
    print(f"  [correction B]: proved ||dot_Z0^uncent||_L2 <= {mp.nstr(iv_hi(dotZ0_total_uncent_L2), 8)} (earlier constant 0.35), ||dx_surr/eps||_L8 <= {mp.nstr(iv_hi(dx_surr_L8_per_eps), 8)}")
    print(f"  [correction C]: KS mixed cross-derivative C_mix_KS_uncent <= {mp.nstr(iv_hi(C_mix_KS_uncent), 10)} (WA-amplified <= {mp.nstr(iv_hi(WA_amp_Q * C_mix_KS_uncent), 10)})")
    print(f"  [correction E]: nonlinear KS shortfall coeff C_sf_KS <= {mp.nstr(iv_hi(C_sf_KS_true), 10)}")

    for eps_s in ["3e-9", "1e-9", "3e-10"]:
        ev = mp.iv.mpf(eps_s)
        # First apply correction A alone to the recorded numbers:
        earlier_row = earlier_json["sweep_rows"][eps_s]
        earlier_r2_s2 = mp.iv.mpf(earlier_row["r2_stage2_psi_hi"])
        earlier_dUB = mp.iv.mpf(earlier_row["dUB_L4_iv"]["hi"])
        pin_w_35 = C_IV * mp.iv.sqrt(Tw / (mp.iv.mpf("2") * SIG_SQ_IV))
        dUB_with_WA_only = earlier_dUB + pin_w_35 * (WA_amp_Q - mp.iv.mpf("1")) * earlier_r2_s2

        # Full repaired evaluation at L_off = 22.0:
        tail_amp = mp.iv.sqrt(phi_l2_sq + b2_nov_psi * mp.iv.exp(ev * ev * b2_nov_psi / (mp.iv.mpf("2") * alpha_e)))
        term_tail = C_IV * (mp.iv.mpf("1") / (mp.iv.mpf("2") * SIG_IV)) * tail_amp * mp.iv.sqrt(e_tail_factor_35) * ev
        term_lin = w_bar_22 * s1_certified_repaired_iv * ev + term_tail
        rep = eval_repaired_r2_and_window_iv(ev, wash_22, Tw)
        dUB_rep_22 = term_lin + rep["term_sf_ks"] + rep["term_kl_direct"] + rep["term_pinsker"] + rep["term_cross_L4"]
        passes_22 = bool(iv_hi(UB_REF_IV + dUB_rep_22) < iv_lo(UB_REF_IV))
        print(
            f"    eps={eps_s:>5s}: earlier dUB_L4={earlier_row['dUB_L4_iv']['hi']:>22s} | "
            f"with correction A alone={mp.nstr(iv_hi(dUB_with_WA_only), 9):>13s} | "
            f"full repaired (L_off=22)={mp.nstr(iv_hi(dUB_rep_22), 9):>13s} (PASS={passes_22})"
        )
        band_comparison[eps_s] = {
            "earlier_dUB_L4_hi": earlier_row["dUB_L4_iv"]["hi"],
            "dUB_with_correction_A_only_hi": mp.nstr(iv_hi(dUB_with_WA_only), 14),
            "full_repaired_Loff22_dUB_L4_iv": iv_dict(dUB_rep_22, 16),
            "full_repaired_Loff22_beats_reference": passes_22,
        }
    assert iv_lo(mp.iv.mpf(band_comparison["3e-9"]["dUB_with_correction_A_only_hi"])) > 0, (
        "correction A alone must change the sign at eps=3e-9"
    )
    assert all(not rec["full_repaired_Loff22_beats_reference"] for rec in band_comparison.values())

    # =========================================================================
    # SECTION 4: Corrected bounds in regimes I and II
    # =========================================================================
    print("\n--- SECTION 4: CORRECTED BOUNDS (REGIME I AND REGIME II) ---")

    # Regime I: Tw = 3.5 window with L_off = 26.0, L_on = 44.0 (w_bar = 42/70 = 3/5)
    w_bar_26 = mp.iv.mpf("42") / mp.iv.mpf("70")
    regime1_rows = {}
    print("  [Regime I: Tw=3.5 window, L_off=26.0, L_on=44.0, w_bar=3/5]")
    for eps_s in ["3e-11", "1e-11", "5e-12"]:
        ev = mp.iv.mpf(eps_s)
        tail_amp = mp.iv.sqrt(phi_l2_sq + b2_nov_psi * mp.iv.exp(ev * ev * b2_nov_psi / (mp.iv.mpf("2") * alpha_e)))
        term_tail = C_IV * (mp.iv.mpf("1") / (mp.iv.mpf("2") * SIG_IV)) * tail_amp * mp.iv.sqrt(e_tail_factor_35) * ev
        term_lin = w_bar_26 * s1_certified_repaired_iv * ev + term_tail
        rep = eval_repaired_r2_and_window_iv(ev, wash_26, Tw)
        dUB = term_lin + rep["term_sf_ks"] + rep["term_kl_direct"] + rep["term_pinsker"] + rep["term_cross_L4"]
        UB = UB_REF_IV + dUB
        beats = bool(iv_hi(UB) < iv_lo(UB_REF_IV))
        print(
            f"    eps={eps_s:>5s} | lin={mp.nstr(iv_hi(term_lin), 8):>12s} | pin*r2={mp.nstr(iv_hi(rep['term_pinsker']), 8):>11s} | "
            f"cross_L4={mp.nstr(iv_hi(rep['term_cross_L4']), 8):>11s} | dUB_L4={mp.nstr(iv_hi(dUB), 9):>14s} | UB.hi={mp.nstr(iv_hi(UB), 19)} ({beats})"
        )
        regime1_rows[eps_s] = {
            "eps": eps_s,
            "term_lin_net_iv": iv_dict(term_lin, 16),
            "term_sf_ks_hi": mp.nstr(iv_hi(rep["term_sf_ks"]), 14),
            "term_kl_direct_hi": mp.nstr(iv_hi(rep["term_kl_direct"]), 14),
            "term_pinsker_WA_hi": mp.nstr(iv_hi(rep["term_pinsker"]), 14),
            "term_cross_L4_hi": mp.nstr(iv_hi(rep["term_cross_L4"]), 14),
            "dUB_L4_iv": iv_dict(dUB, 16),
            "UB_W5_L4_iv": iv_dict(UB, 20),
            "beats_UB_reference": beats,
        }
    assert regime1_rows["1e-11"]["beats_UB_reference"] is True

    # Regime II: 3-cycle Washout Localization (L_off = 34.0, L_on = 44.0, L_per = 78.0, w_bar = 7/13)
    #   No non-Gaussian tail weight is assumed.
    #   First-order slope truncation for |S - t| >= L_on = 44.0 explicitly bounded and subtracted in mpmath.iv:
    #   - S_fg(|s| >= 44.0): h_1, h_2 decay at rate >= alpha_e = 1.7666 => O(e^{-alpha_e * 44}) < 1e-32!
    #   - S_phi(|s_s + tau| >= 44.0):
    #       On R1 (u + v >= 44 => u >= 22 or v >= 22): Term 1 decays as e^{-2a*22} = 1.85e-6 or e^{-alpha_e*22};
    #       Term 2 (n >= 3) decays as e^{-4a*22} = 3.43e-12 or e^{-alpha_e*22}.
    #       On R2 (u >= 44) and R3 (v >= 44): decays as e^{-alpha_e * 44} = 1.75e-34!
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
    s1_3cyc_certified_iv = s1_certified_repaired_iv + mp.iv.mpf([-s1_trunc_44_total_ub, s1_trunc_44_total_ub])
    assert iv_hi(s1_3cyc_certified_iv) < mp.mpf("-0.000417")

    w_bar_34 = mp.iv.mpf("42") / mp.iv.mpf("78")
    T_half_3cyc = mp.iv.mpf("117.0")  # full 3-cycle span [t_{k-1}^*, t_{k+2}^*] of length 3 * 78.0 = 234.0s
    # Exact non-normal-Fe-safe post-t_{k+2}^* integrated Pinsker bound + past/future conditional decoupling:
    #   For t = 34.0 + tau (tau >= 0), ||E_{34+tau}||_F <= ||E_tau||_F * ||E_{34}||_F, K(t) >= D_0, P_dir(t) >= P_dir(34),
    #   and K_{Sigma_Z}(t)^{-1} <= Sigma_Z - P^*. Integrating hell(34 + tau)^2 over tau in [0, inf) uses M_Fe_int_sq
    #   and exact_expm_L4_iv without any eigenvector condition-number M_F = 1 assumption!
    E34_mat = expm_hurwitz_iv(eigs, V, W, mp.iv.mpf("34.0"))
    E34_frob = frob_norm_iv(E34_mat)
    D0_inv_frob = frob_norm_iv(inv3_iv(D_0))
    Pstar_inv_frob = frob_norm_iv(P_star_inv)
    diff_SZ_P_frob = frob_norm_iv(diff_SZ_P)
    # Upper bound on int_0^inf ||E_tau||_F^4 dtau via sup_{tau>=0}||E_tau||_F^2 * M_Fe_int_sq:
    sup_Etau_frob = sum(frob_norm_iv(E_mats[p]) for p in range(3))
    M_Fe_int_4_ub = (sup_Etau_frob * sup_Etau_frob) * M_Fe_int_sq
    c_hell1_sq_34 = (
        mp.iv.mpf("2") * mp.iv.sqrt(mp.iv.mpf("12") * cT_SZ_c * cT_SZ_c) * mp.iv.sqrt(mp.iv.mpf("3"))
        * (mp.iv.mpf("4") * tr_Sigma_Z) / (mp.iv.mpf("2") * wash_34["lam_min_P_dir"])
        * ((E34_frob * D0_inv_frob * Pstar_inv_frob) ** 2)
    )
    c_hell2_sq_34 = (
        mp.iv.mpf("4") * u_c * mp.iv.mpf("0.25")
        * ((Pstar_inv_frob * diff_SZ_P_frob * (E34_frob ** 2)) ** 2)
    )
    int_post_b_hell_sq = mp.iv.mpf("8") * c_hell1_sq_34 * M_Fe_int_sq + mp.iv.mpf("2") * c_hell2_sq_34 * M_Fe_int_4_ub
    pin_post_b_3cyc = mp.iv.sqrt(int_post_b_hell_sq / (mp.iv.mpf("4") * SIG_SQ_IV))
    post_3cyc_tail_dUB = C_IV * (mp.iv.mpf("3") * wash_34["TV_to_CARE"] + pin_post_b_3cyc)

    regime2_rows = {}
    print(f"\n  [Regime II: 3-cycle Washout Localization, L_off=34.0, L_on=44.0, w_bar=7/13, 2*T_half=234.0s]")
    print(f"    |s1(|t-S|>=44) truncation| <= {mp.nstr(s1_trunc_44_total_ub, 8)}   post_3cyc_loc_dUB <= {mp.nstr(iv_hi(post_3cyc_tail_dUB), 8)}")
    for eps_s in ["3e-13", "2e-13", "1e-13", "3e-14"]:
        ev = mp.iv.mpf(eps_s)
        term_lin = w_bar_34 * s1_3cyc_certified_iv * ev
        rep = eval_repaired_r2_and_window_iv(ev, wash_34, T_half_3cyc)
        dUB = term_lin + rep["term_sf_ks"] + rep["term_kl_direct"] + rep["term_pinsker"] + rep["term_cross_L4"] + post_3cyc_tail_dUB
        UB = UB_REF_IV + dUB
        beats = bool(iv_hi(UB) < iv_lo(UB_REF_IV))
        print(
            f"    eps={eps_s:>5s} | lin={mp.nstr(iv_hi(term_lin), 8):>12s} | pin*r2={mp.nstr(iv_hi(rep['term_pinsker']), 8):>11s} | "
            f"cross_L4={mp.nstr(iv_hi(rep['term_cross_L4']), 8):>11s} | dUB_L4={mp.nstr(iv_hi(dUB), 9):>14s} | UB.hi={mp.nstr(iv_hi(UB), 22)} ({beats})"
        )
        regime2_rows[eps_s] = {
            "eps": eps_s,
            "term_lin_3cyc_iv": iv_dict(term_lin, 16),
            "term_sf_ks_hi": mp.nstr(iv_hi(rep["term_sf_ks"]), 14),
            "term_kl_direct_hi": mp.nstr(iv_hi(rep["term_kl_direct"]), 14),
            "term_pinsker_WA_hi": mp.nstr(iv_hi(rep["term_pinsker"]), 14),
            "term_cross_L4_hi": mp.nstr(iv_hi(rep["term_cross_L4"]), 14),
            "term_3cyc_washout_loc_hi": mp.nstr(iv_hi(post_3cyc_tail_dUB), 14),
            "dUB_L4_iv": iv_dict(dUB, 16),
            "UB_W5_L4_iv": iv_dict(UB, 24),
            "beats_UB_reference": beats,
        }
    assert regime2_rows["2e-13"]["beats_UB_reference"] is True
    assert regime2_rows["1e-13"]["beats_UB_reference"] is True
    assert regime2_rows["3e-14"]["beats_UB_reference"] is True

    elapsed = round(time.time() - t0, 4)

    payload = {
        "description": "regenerated inputs of verify_g5_loc_band_repaired.py",
        "dps_mp": 110,
        "dps_iv": 80,
        "workers": WORKERS,
        "dont_write_bytecode": sys.dont_write_bytecode,
        "headline_bounds": {
            "earlier_band_3e10_to_3e9_at_Loff22": "fails after corrections A to E; see stage2_constants",
            "regime_I_repaired_Tw35_Loff26_eps_1e11_dUB_L4_hi": regime1_rows["1e-11"]["dUB_L4_iv"]["hi"],
            "regime_I_repaired_Tw35_Loff26_eps_1e11_UB_W5_L4_hi": regime1_rows["1e-11"]["UB_W5_L4_iv"]["hi"],
            "regime_II_unconditional_3cyc_Loff34_eps_2e13_dUB_L4_hi": regime2_rows["2e-13"]["dUB_L4_iv"]["hi"],
            "regime_II_unconditional_3cyc_Loff34_eps_2e13_UB_W5_L4_hi": regime2_rows["2e-13"]["UB_W5_L4_iv"]["hi"],
            "regime_II_unconditional_3cyc_Loff34_eps_1e13_dUB_L4_hi": regime2_rows["1e-13"]["dUB_L4_iv"]["hi"],
            "regime_II_unconditional_3cyc_Loff34_eps_1e13_UB_W5_L4_hi": regime2_rows["1e-13"]["UB_W5_L4_iv"]["hi"],
        },
        "pillar_1_open_surgical_1_audit": {
            "weinstein_aronszajn_max_err": mp.nstr(wa_err_max, 6),
            "norm_gam1_sq_err": mp.nstr(iv_abs_hi(norm_gam1_sq - mp.iv.mpf("1")), 6),
            "markov_s_ge_0_pole_cancellation_err": mp.nstr(non_a_pole_err, 6),
            "wa_k1_identity_err": mp.nstr(wa_k1_id_err, 6),
            "wa_k2_identity_err": mp.nstr(wa_k2_id_err, 6),
            "weighted_gam1n_sup_ratio": mp.nstr(gam1n_sup_ratio, 8),
            "gam1n_L1_bounds_vs_Ke0_L1": {
                "gam1n_L1_lb": mp.nstr(g1n_L1_true_lb, 10),
                "gam1n_L1_ub": mp.nstr(g1n_L1_true_ub, 10),
                "Ke0_L1_hi": mp.nstr(k0_L1_hi, 10),
                "Kee_L1_hi": mp.nstr(ke_L1_hi, 10),
            },
            "ds1_k1_exact_iv": iv_dict(ds1_k1_exact_iv, 14),
            "ds1_k2_exact_iv": iv_dict(ds1_k2_exact_iv, 14),
            "ds1_k3_to_24_direct_2d_box_ub": mp.nstr(ds1_k3_to_24_rep, 12),
            "ds1_kge25_geom_ub": mp.nstr(ds1_kge25_rep, 12),
            "delta_s1_phi_repaired_iv": iv_dict(delta_s1_phi_repaired_iv, 14),
            "delta_s1_phi_repaired_abs_ub": mp.nstr(iv_abs_hi(delta_s1_phi_repaired_iv), 12),
            "s1_certified_repaired_iv": iv_dict(s1_certified_repaired_iv, 18),
        },
        "stage2_constants": {
            "C_P1_ub": mp.nstr(iv_hi(C_P1), 12),
            "C_EP_ub_repaired_bootstrap_verified": mp.nstr(iv_hi(C_EP), 12),
            "C_L1_ub": mp.nstr(iv_hi(C_L1), 12),
            "C_EL_ub": mp.nstr(iv_hi(C_EL), 12),
            "C_r_lin_exact_ito_with_cnorm": mp.nstr(iv_hi(C_r_lin_exact_ito), 12),
            "WA_canonical_Q_amplification": iv_dict(WA_amp_Q, 14),
            "K_fb_pinsker_Lon44_vs_Tw35_ratio": mp.nstr(iv_lo(kfb_underest_ratio), 10),
            "proved_dotZ0_uncent_L2_ub": mp.nstr(iv_hi(dotZ0_total_uncent_L2), 12),
            "proved_phiQ_L8_ub": mp.nstr(iv_hi(phiQ_L8), 12),
            "proved_dx_surr_L8_per_eps_ub": mp.nstr(iv_hi(dx_surr_L8_per_eps), 12),
            "C_mix_KS_uncent_ub": mp.nstr(iv_hi(C_mix_KS_uncent), 12),
            "C_mix_KS_canonical_Q_ub": mp.nstr(iv_hi(WA_amp_Q * C_mix_KS_uncent), 12),
            "C_sf_KS_true_ub": mp.nstr(iv_hi(C_sf_KS_true), 12),
            "commitment_horizon_T_comm": iv_dict(T_comm_iv, 14),
            "earlier_band_comparison": band_comparison,
        },
        "surgical_repair_closures": {
            "regime_I_Tw35_Loff26_Lon44": regime1_rows,
            "regime_II_unconditional_3cyc_Loff34_Lon44": {
                "L_off": "34.0",
                "L_on": "44.0",
                "L_per": "78.0",
                "w_bar": "7/13",
                "T_half_3cyc": "117.0",
                "s1_trunc_ge44_ub": mp.nstr(s1_trunc_44_total_ub, 10),
                "s1_3cyc_certified_iv": iv_dict(s1_3cyc_certified_iv, 18),
                "rows": regime2_rows,
            },
        },
        "elapsed_s": elapsed,
    }

    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2)

    print("\n" + "=" * 104)
    print("The earlier band [3e-10, 3e-9] at L_off=22 fails after corrections A and B.")
    print("Corrected bounds [interval arithmetic, dps=80]:")
    print("  The Regime I line holds only under an unproved tail-decay hypothesis. It certifies nothing, and the book "
          "claims nothing there.")
    print(f"  Regime I  (Tw=3.5, L_off=26, eps*=1e-11):  UB_W5_L4.hi = {regime1_rows['1e-11']['UB_W5_L4_iv']['hi']} < {UB_REF_STR}")
    print(f"  Regime II (3-cyc, L_off=34, eps*=1e-13):   UB_W5_L4.hi = {regime2_rows['1e-13']['UB_W5_L4_iv']['hi']} < {UB_REF_STR}")
    print(f"Elapsed: {elapsed}s  |  Saved JSON: {OUT_JSON}  |  EXIT 0")
    print("=" * 104)


if __name__ == "__main__":
    main()
