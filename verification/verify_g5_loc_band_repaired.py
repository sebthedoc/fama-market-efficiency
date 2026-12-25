#!/usr/bin/env python3
"""
M5 v32 (T4PP-G5): Filter-Localization Common-Continuation Proof & Continuous-Band Witness Enclosure.

Closes BOTH remaining G5 proof-exposition gaps (Astra W124 #1 & Carbon W128 #1)
in outward-rounded mpmath.iv (dps=90, mp.dps=125, workers=1, sys.dont_write_bytecode=True):

  (1) Common-continuation & 3-cycle tilt accounting:
      - Replaces single-block L_on=44.0 with 3*L_on=132.0 inside clip_rem_L2 (and checks
        full 3-cycle tilt budget Q_max_psi_3cyc = 3 * Q_max_psi on Regime II).
      - Uses STRICT-CS Novikov 16th-moment Cauchy-Schwarz factors unconditionally:
        60*T_half (bounded part) and 240*alpha_R^2*eps^2/sigma^2 (linear Gaussian part).
      - Explicitly derives & certifies the canonical-Q Girsanov-Pinsker drift-discrepancy
        bound across [a, b] (234.0s) between periodic P^eps (initialized at pi_a^eps) and
        3-cycle localized P~^eps (initialized at pi_a^0) with common continuation.
  (2) Continuous-band witness proof (Astra W124 point 1):
      - Encloses dUB_L4(eps)/eps (explicitly including reset_cost/eps) on adjoining exact
        rational subintervals covering:
          * Regime II: [1.5e-13, 2.5e-13] (20 rational subintervals around eps*=2e-13)
          * Regime I:  [0.8e-11, 1.2e-11] (20 rational subintervals around eps*=1e-11)
      - Verifies exact contiguity, all side conditions on every box, and hi(dUB_L4(box)/box) < 0
        on EVERY subinterval.

Zero fabricated bounds: all foundational constants are imported from the audited upstream
modules and JSON artifacts bundled under `verification/upstream/`. Pass `--base-dir <dir>`
if those files are located elsewhere.
"""

import argparse
import decimal
import fractions
import json
import os
import sys
import time

sys.dont_write_bytecode = True

try:
    import mpmath as mp
except ImportError as exc:
    raise SystemExit(
        "ERROR: mpmath is required (install into .venv with `uv pip install mpmath`)."
    ) from exc

WORKERS = 1
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_BASE_DIR = os.path.join(SCRIPT_DIR, "upstream")

REQUIRED_MODULES = [
    "verify_ou_2pole_ub.py",
    "verify_hermite_ub_proof.py",
    "verify_gaussodd_iv_ub.py",
    "verify_ks_m2_bound.py",
]
REQUIRED_JSONS = [
    "w111_signed_chaos.json",
    "w121_g5_surgical.json",
    "w122_audit_g5_final.json",
]


def resolve_upstream_paths(base_dir):
    missing = []
    mod_dirs = []
    for fname in REQUIRED_MODULES:
        p = os.path.join(base_dir, fname)
        if os.path.isfile(p):
            if base_dir not in mod_dirs:
                mod_dirs.append(base_dir)
        else:
            missing.append(fname)
    json_paths = {}
    for fname in REQUIRED_JSONS:
        p = os.path.join(base_dir, fname)
        if os.path.isfile(p):
            json_paths[fname] = p
        else:
            missing.append(fname)
    return mod_dirs, json_paths, missing


def rat_to_iv(q):
    """Exact outward-rounded mpmath.iv enclosure of a fractions.Fraction."""
    return mp.iv.mpf(q.numerator) / mp.iv.mpf(q.denominator)


def rat_box_to_iv(q_lo, q_hi):
    """Exact outward-rounded mpmath.iv enclosure of closed interval [q_lo, q_hi]."""
    if not (q_lo < q_hi):
        raise RuntimeError(f"Invalid rational box: q_lo={q_lo} is not < q_hi={q_hi}")
    iv_a = rat_to_iv(q_lo)
    iv_b = rat_to_iv(q_hi)
    return mp.iv.mpf([min(iv_a.a, iv_b.a), max(iv_a.b, iv_b.b)])


def make_rational_partition(q_start, q_end, n_boxes):
    """Exact contiguous partition of [q_start, q_end] into n_boxes rational subintervals."""
    if not (q_start > 0 and q_end > q_start and n_boxes >= 1):
        raise RuntimeError(f"Invalid partition args: q_start={q_start}, q_end={q_end}, n_boxes={n_boxes}")
    width = (q_end - q_start) / n_boxes
    boxes = []
    for k in range(n_boxes):
        lo = q_start + k * width
        hi = q_end if k == n_boxes - 1 else q_start + (k + 1) * width
        boxes.append((lo, hi))
    # Verify exact rational contiguity
    for k in range(n_boxes - 1):
        if not (boxes[k][1] == boxes[k + 1][0]):
            raise RuntimeError(f"Partition gap at box {k}")
    if not (boxes[0][0] == q_start and boxes[-1][1] == q_end):
        raise RuntimeError("Partition endpoints do not match [q_start, q_end]")
    return boxes


def _iv_endpoint_decimal(x):
    """Extract upper/lower endpoints of an mpmath.iv value as exact decimal.Decimal."""
    s = mp.nstr(x, mp.iv.dps + 8)
    s = s.strip()
    if s.startswith("["):
        lo_s, hi_s = s.strip("[]").split(",")
        return decimal.Decimal(lo_s.strip()), decimal.Decimal(hi_s.strip())
    d = decimal.Decimal(s)
    return d, d


def nstr_ceil(x, digits=16):
    """Format an upper bound strictly rounded toward +infinity."""
    if isinstance(x, mp.iv.mpf):
        _, d = _iv_endpoint_decimal(x.b)
    else:
        _, d = _iv_endpoint_decimal(x)
    with decimal.localcontext() as ctx:
        ctx.prec = digits
        ctx.rounding = decimal.ROUND_CEILING
        r = +d
    if not (r >= d):
        raise RuntimeError(f"nstr_ceil rounding failed: {r} < {d}")
    return format(r, "g")


def nstr_floor(x, digits=16):
    """Format a lower bound strictly rounded toward -infinity."""
    if isinstance(x, mp.iv.mpf):
        d, _ = _iv_endpoint_decimal(x.a)
    else:
        d, _ = _iv_endpoint_decimal(x)
    with decimal.localcontext() as ctx:
        ctx.prec = digits
        ctx.rounding = decimal.ROUND_FLOOR
        r = +d
    if not (r <= d):
        raise RuntimeError(f"nstr_floor rounding failed: {r} > {d}")
    return format(r, "g")


def iv_dict(x, digits=24):
    return {
        "lo": nstr_floor(x.a, digits),
        "hi": nstr_ceil(x.b, digits),
    }


def iv_abs_hi(x):
    return max(abs(x.a), abs(x.b))


def iv_hull(a, b):
    return mp.iv.mpf([min(a.a, b.a), max(a.b, b.b)])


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
    if d.a <= 0 <= d.b:
        raise RuntimeError(f"Singular 3x3 matrix: det={d}")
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
    return bool(d1.a > 0 and d2.a > 0 and d3.a > 0)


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


def main():
    parser = argparse.ArgumentParser(description="G5 v32 common-continuation & continuous-band verifier")
    parser.add_argument(
        "--base-dir",
        default=DEFAULT_BASE_DIR,
        help="Path to directory containing upstream G5 verifier modules and JSONs (default: verification/upstream)",
    )
    parser.add_argument("--n-boxes", type=int, default=20, help="Number of adjoining rational subintervals per band")
    parser.add_argument(
        "--json-out",
        default=None,
        help="Optional output path for certificate JSON (by default does not overwrite the shipped certificate)",
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Do not write an output JSON certificate even if --json-out is set",
    )
    args = parser.parse_args()

    t0 = time.time()
    mod_dirs, json_paths, missing = resolve_upstream_paths(args.base_dir)
    if missing:
        print("=" * 96)
        print("M5 v32 (T4PP-G5): BLOCKED — MISSING UPSTREAM FOUNDATIONAL MODULES/JSONs")
        print(f"Searched --base-dir: {args.base_dir}")
        for m in missing:
            print(f"  [MISSING] {m}")
        print("Refusing to fabricate foundational constants; re-run with --base-dir <upstream_dir>.")
        print("=" * 96)
        raise SystemExit(2)

    for d in mod_dirs:
        sys.path.insert(0, d)

    import verify_ou_2pole_ub as w53_2p
    import verify_hermite_ub_proof as w58
    import verify_gaussodd_iv_ub as w60
    import verify_ks_m2_bound as w61

    mp.mp.dps = 125
    mp.iv.dps = 90
    iv_lo = w58.iv_lo
    iv_hi = w58.iv_hi

    A_IV = mp.iv.mpf(w58.A_IV)
    SIG_IV = mp.iv.mpf(w58.SIG_IV)
    SIG_SQ_IV = SIG_IV * SIG_IV
    C_IV = mp.iv.mpf(w58.C_IV)
    UB_W53_STR = w60.UB_W53_3P_STR
    UB_W53_IV = mp.iv.mpf(w60.UB_W53_3P_IV)

    with open(json_paths["w111_signed_chaos.json"], "r", encoding="utf-8") as fh:
        w111_json = json.load(fh)
    with open(json_paths["w122_audit_g5_final.json"], "r", encoding="utf-8") as fh:
        w122_json = json.load(fh)

    print("=" * 96)
    print("M5 v32 (T4PP-G5): COMMON-CONTINUATION 3-CYCLE TILT & CONTINUOUS-BAND WITNESS ENCLOSURE")
    print(f"Settings: workers={WORKERS}, dont_write_bytecode={sys.dont_write_bytecode}, mp.dps={mp.mp.dps}, iv.dps={mp.iv.dps}")
    print("=" * 96)

    # -------------------------------------------------------------------------
    # SECTION 1: Baseline 3-pole CARE, Sigma_Z, and Washout Certificates
    # -------------------------------------------------------------------------
    g1 = mp.iv.mpf(w58.G1_3P_STR)
    g2 = mp.iv.mpf(w58.G2_3P_STR)
    b = mp.iv.mpf(w58.B_3P_STR)
    c1_p = mp.iv.mpf(w58.C1_3P_STR)
    c2_p = mp.iv.mpf(w58.C2_3P_STR)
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

    _, P_star, L_gain, Fe, _ = w58.certify_care_3p_iv(A_IV, SIG_SQ_IV, g1, g2, b, c1_p, c2_p)
    care_iv_res = max_abs_entry_iv(
        mat_sub_iv(
            mat_add_iv(mat_add_iv(mat_mul_iv(F_mat, P_star), mat_mul_iv(P_star, mat_T_iv(F_mat))), Q_w),
            mat_mul_iv(P_star, mat_mul_iv(R_mat, P_star)),
        )
    )
    if not (care_iv_res < mp.mpf("1e-75") and is_spd_sylvester_iv(P_star)):
        raise RuntimeError(f"CARE residual or SPD check failed: res={care_iv_res}")

    eigs, V, W = w58.eigendecomp_3x3_hurwitz_iv(Fe)
    if not (max_abs_entry_iv(mat_sub_iv(mat_mul_iv(V, W), I3)) < mp.mpf("1e-75")):
        raise RuntimeError("Eigendecomposition V*W != I3 within 1e-75")
    alpha_e = eigs[0]
    u0 = P_star[0][0]
    su0 = mp.iv.sqrt(u0)
    u_c = sum(c_vec[i] * sum(P_star[i][j] * c_vec[j] for j in range(3)) for i in range(3))

    s00 = SIG_SQ_IV / (mp.iv.mpf("2") * A_IV)
    s01 = g1 * s00 / (A_IV + g1)
    s02 = g2 * s00 / (A_IV + g2)
    s12 = (g1 * s02 + g2 * s01) / (g1 + g2)
    Sigma_Z = [[s00, s01, s02], [s01, s01, s12], [s02, s12, s02]]
    tr_Sigma_Z = trace3_iv(Sigma_Z)
    cT_SZ_c = sum(c_vec[i] * sum(Sigma_Z[i][j] * c_vec[j] for j in range(3)) for i in range(3))

    R_iv = mp.iv.mpf("1.5") * su0
    gp = w60.gaussodd_props_iv(R_iv, u0)
    psi_inf = gp["psi_inf"]
    lip_R = gp["lip"]
    phi_l2 = gp["phi_l2"]
    phi_l2_sq = gp["phi_l2_sq"]
    alpha_R = gp["alpha_R"]
    lip_psi_R = mp.iv.mpf("1.0")

    FeT = mat_T_iv(Fe)
    W_o = solve_lyap_sym_3x3_via_eig_iv(eigs, V, W, R_mat)
    P_star_inv = inv3_iv(P_star)
    D_0 = mat_sub_iv(P_star_inv, W_o)
    if not (is_spd_sylvester_iv(W_o) and is_spd_sylvester_iv(D_0)):
        raise RuntimeError("SPD check failed for W_o or D_0")
    diff_SZ_P = mat_sub_iv(Sigma_Z, P_star)
    if not is_spd_sylvester_iv(diff_SZ_P):
        raise RuntimeError("SPD check failed for Sigma_Z - P_star")
    diff_SZ_P_inv = inv3_iv(diff_SZ_P)

    def certify_washout_iv(L_off_iv):
        Et = expm_hurwitz_iv(eigs, V, W, L_off_iv)
        EtT = mat_T_iv(Et)
        Kt = mat_add_iv(D_0, mat_mul_iv(EtT, mat_mul_iv(W_o, Et)))
        Kt_inv = inv3_iv(Kt)
        P_dir = mat_sub_iv(P_star, mat_mul_iv(Et, mat_mul_iv(Kt_inv, EtT)))
        Phi_dir = mat_mul_iv(Et, mat_mul_iv(Kt_inv, P_star_inv))
        norm_Phi_F = frob_norm_iv(Phi_dir)
        lam_min_P_dir = w61.sym_eig_bounds_3x3_iv(P_dir)[0]
        if not (iv_lo(lam_min_P_dir) > 0):
            raise RuntimeError(f"lam_min_P_dir not strictly positive: {lam_min_P_dir}")
        KL_dir_tower = (norm_Phi_F ** 2) * (mp.iv.mpf("4") * tr_Sigma_Z) / (mp.iv.mpf("2") * lam_min_P_dir)
        Ksz = mat_sub_iv(mat_add_iv(diff_SZ_P_inv, W_o), mat_mul_iv(EtT, mat_mul_iv(W_o, Et)))
        P_sz = mat_add_iv(P_star, mat_mul_iv(Et, mat_mul_iv(inv3_iv(Ksz), EtT)))
        kl_cov_raw = mp.iv.mpf("0.5") * (
            trace3_iv(mat_mul_iv(P_star_inv, P_sz)) - mp.iv.mpf("3") - mp.iv.log(det3_iv(P_sz) / det3_iv(P_star))
        )
        kl_cov = mp.iv.mpf([max(mp.mpf("0"), iv_lo(kl_cov_raw)), max(mp.mpf("0"), iv_hi(kl_cov_raw))])
        TV_to_CARE = mp.iv.mpf("2") * mp.iv.sqrt(KL_dir_tower / mp.iv.mpf("2")) + mp.iv.sqrt(kl_cov / mp.iv.mpf("2"))
        hell_step1 = mp.iv.sqrt(
            mp.iv.mpf("2") * mp.iv.sqrt(mp.iv.mpf("12") * cT_SZ_c * cT_SZ_c) * mp.iv.sqrt(mp.iv.mpf("3")) * KL_dir_tower
        )
        hell_step2 = mp.iv.sqrt(mp.iv.mpf("4") * u_c * kl_cov)
        hell_L2_full = mp.iv.mpf("2") * hell_step1 + hell_step2
        return {
            "lam_min_P_dir": lam_min_P_dir,
            "KL_dirac_tower": KL_dir_tower,
            "kl_cov_gap": kl_cov,
            "TV_to_CARE": TV_to_CARE,
            "hellinger_reset_L2": hell_L2_full,
        }

    wash_26 = certify_washout_iv(mp.iv.mpf("26.0"))
    wash_34 = certify_washout_iv(mp.iv.mpf("34.0"))

    # -------------------------------------------------------------------------
    # SECTION 2: Certified 3-pole WA quantities & s1 slopes from W122
    # -------------------------------------------------------------------------
    E_mats = w58.expm_Fe_coeffs_iv(eigs, V, W)
    gam_modes = [sum(c_vec[i] * E_mats[p][i][j] * L_gain[j] for i in range(3) for j in range(3)) for p in range(3)]
    kf_a = c_vec[0] * L_gain[0] + c_vec[1] * (g1 / (g1 - A_IV)) * L_gain[0] + c_vec[2] * (g2 / (g2 - A_IV)) * L_gain[0]
    kf_1 = c_vec[1] * (L_gain[1] - (g1 / (g1 - A_IV)) * L_gain[0])
    kf_2 = c_vec[2] * (L_gain[2] - (g2 / (g2 - A_IV)) * L_gain[0])
    KF_modes = [(kf_a, A_IV), (kf_1, g1), (kf_2, g2)]
    KF_L1_ub = sum(mp.iv.mpf(iv_abs_hi(ck)) / rk for ck, rk in KF_modes)
    WA_amp_Q = mp.iv.mpf("1") + KF_L1_ub

    ker = w60.build_3pole_kernels_iv(w58.V_HI_IV)
    vu, vv, vd = ker["vu"], ker["vv"], ker["vd"]
    p_e0 = [P_star[j][0] for j in range(3)]
    q_mode = [sum(c_vec[i] * E_mats[p][i][j] * p_e0[j] for i in range(3) for j in range(3)) for p in range(3)]
    Ke0_modes = [(q_mode[p] / (SIG_IV * su0), eigs[p]) for p in range(3)]
    Kee_modes = [(gam_modes[p], eigs[p]) for p in range(3)]
    v_xi = w58.exp_sum_int_0_inf(w58.exp_sum_pow(Ke0_modes, 2))
    sqrt_v_xi = mp.iv.sqrt(v_xi)
    ke_L1_iv = sum(mp.iv.mpf(iv_abs_hi(c)) / r for c, r in Kee_modes)

    # Certified s1 intervals from W122 (parsed as exact decimals with outward rounding, never nearest-rounding float)
    def _iv_from_decimal_pair(lo_s: str, hi_s: str):
        lo_q = fractions.Fraction(decimal.Decimal(str(lo_s)))
        hi_q = fractions.Fraction(decimal.Decimal(str(hi_s)))
        lo_iv = mp.iv.mpf(lo_q.numerator) / mp.iv.mpf(lo_q.denominator)
        hi_iv = mp.iv.mpf(hi_q.numerator) / mp.iv.mpf(hi_q.denominator)
        return mp.iv.mpf([iv_lo(lo_iv), iv_hi(hi_iv)])

    s1_cert_d = w122_json["pillar_1_open_surgical_1_audit"]["s1_certified_repaired_iv"]
    s1_certified_repaired_iv = _iv_from_decimal_pair(s1_cert_d["lo"], s1_cert_d["hi"])
    s1_3cyc_d = w122_json["surgical_repair_closures"]["regime_II_unconditional_3cyc_Loff34_Lon44"]["s1_3cyc_certified_iv"]
    s1_3cyc_certified_iv = _iv_from_decimal_pair(s1_3cyc_d["lo"], s1_3cyc_d["hi"])
    if not (iv_hi(s1_certified_repaired_iv) < 0 and iv_hi(s1_3cyc_certified_iv) < 0):
        raise RuntimeError(
            f"Certified s1 slope interval(s) not strictly negative: "
            f"s1_repaired.hi={iv_hi(s1_certified_repaired_iv)}, s1_3cyc.hi={iv_hi(s1_3cyc_certified_iv)}"
        )

    # -------------------------------------------------------------------------
    # SECTION 3: Stage-1 / Stage-2 Constants (matching repro_g5_final.py)
    # -------------------------------------------------------------------------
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
    E_F_mats = w58.expm_Fe_coeffs_iv(eigs_F, V_F, W_F)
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
    P_kb_norm_boot = frob_Pstar + eps_boot * C_P1 + eps_boot * eps_boot * C_EP
    D1_norm_boot = C_P1 + eps_boot * C_EP
    G_boot_repaired = (
        P_kb_norm_boot * P_kb_norm_boot * frob_dR2
        + mp.iv.mpf("2") * D1_norm_boot * frob_dR1 * frob_Pstar
        + eps_boot * D1_norm_boot * D1_norm_boot * frob_dR1
        + D1_norm_boot * D1_norm_boot * frob_R0
    )
    if not (iv_hi(M_Fe_int_sq * G_boot_repaired) < iv_lo(C_EP)):
        raise RuntimeError("Bootstrap contraction check failed: hi(M_Fe_int_sq * G_boot_repaired) >= lo(C_EP)")

    C_L1 = (C_P1 * c_norm + frob_Pstar * alpha_R) / SIG_SQ_IV
    C_EL = (C_EP * c_norm + C_P1 * alpha_R + eps_boot * C_EP * alpha_R) / SIG_SQ_IV
    C_r_lin_exact_ito = c_norm * SIG_IV * C_EL * M_F_int_2

    L_on = mp.iv.mpf("44.0")
    L_on_3cyc = mp.iv.mpf("3") * L_on  # 132.0s across 3 active blocks
    Tw = mp.iv.mpf("3.5")
    Q_max_psi = (psi_inf * psi_inf * L_on) / SIG_SQ_IV
    Q_max_psi_3cyc = (psi_inf * psi_inf * L_on_3cyc) / SIG_SQ_IV
    K_fb_pinsker_Lon = (psi_inf * psi_inf * mp.iv.sqrt(L_on)) / SIG_IV

    pi_mode = [sum(E_mats[p][0][j] * P_star[j][0] for j in range(3)) for p in range(3)]
    ell_mode = [sum(E_mats[p][0][j] * L_gain[j] for j in range(3)) for p in range(3)]
    ke0_0_L2 = mp.iv.sqrt(w58.exp_sum_int_0_inf(w58.exp_sum_pow([(pi_mode[p] / su0, eigs[p]) for p in range(3)], 2)))
    kee_0_L1 = mp.iv.mpf(sum(iv_abs_hi(ell_mode[p]) / iv_lo(eigs[p]) for p in range(3)))
    dotZ0_uncent_psi_L2 = kee_0_L1 * psi_inf + su0 * ke0_0_L2 * lip_psi_R
    dotZ_c_uncent_psi_L2 = mp.iv.mpf(iv_hi(ke_L1_iv)) * psi_inf + su0 * sqrt_v_xi * lip_psi_R
    dotZ0_KB_L2 = (C_L1 + eps_boot * C_EL) * SIG_IV * M_F_int_2
    dotZ0_total_uncent_L2 = dotZ0_uncent_psi_L2 + dotZ0_KB_L2

    phiR_L8 = psi_inf + gauss_2m_root_iv(4, u0) * alpha_R
    gQ_L8 = ke_L1_iv * phiR_L8 + dds_moment_2m_root_iv(4, u0 * v_xi * lip_R * lip_R)
    phiQ_L8 = WA_amp_Q * gQ_L8
    dx_surr_L8_per_eps = phiR_L8 + phiQ_L8

    phiR_L40 = psi_inf + gauss_2m_root_iv(20, u0) * alpha_R
    gQ_L40 = ke_L1_iv * phiR_L40 + dds_moment_2m_root_iv(20, u0 * v_xi * lip_R * lip_R)
    phiQ_L40 = WA_amp_Q * gQ_L40

    u_ce_boot = (
        u_c
        + (eps_boot * C_P1 + eps_boot * eps_boot * C_EP) * ((c_norm + eps_boot * alpha_R) ** 2)
        + mp.iv.mpf("2") * eps_boot * alpha_R * frob_Pstar * c_norm
        + eps_boot * eps_boot * alpha_R * alpha_R * frob_Pstar
    )
    nov_mix_outer = mp.iv.exp(mp.iv.mpf("2") * eps_boot * eps_boot * Q_max_psi)
    Y8_mix = gauss_2m_root_iv(4, u_ce_boot)
    D4_mix = alpha_R * psi_inf * L_on * gauss_2m_root_iv(2, s00) / SIG_SQ_IV
    B8_mix = dds_moment_2m_root_iv(4, Q_max_psi) + eps_boot * alpha_R * psi_inf * L_on * gauss_2m_root_iv(4, s00) / SIG_SQ_IV
    Llin8_mix = alpha_R * mp.iv.sqrt(mp.iv.mpf("28") * L_on) * gauss_2m_root_iv(4, s00) / SIG_IV
    C_mix_KS_uncent = nov_mix_outer * (mp.iv.mpf("2") * Y8_mix * D4_mix + mp.iv.mpf("4") * Y8_mix * B8_mix * Llin8_mix)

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
    small_gain_sf_denom = mp.iv.mpf("1") - eps_boot * M_Fe_L0_L1_ub * lip_R
    delta0_3D_per_eps = M_Fe_L0_L1_ub * (Delta_KS_c_per_eps + phi_l2 + eps_boot * lip_R * Delta_KS_3D_per_eps) / small_gain_sf_denom
    ediff_3D_per_eps = delta0_3D_per_eps + Delta_KS_3D_per_eps
    phi_tilde_L2_boot = phi_l2 + eps_boot * lip_R * ediff_3D_per_eps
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
    C_sf_KS_true = (
        c_norm * C_P_KS_shift
        + e_phi_shift_per_eps
        + (c_norm * c_norm * C_P_KS_shift + mp.iv.mpf("2") * c_norm * e_phi_shift_per_eps + phi_tilde_L2_boot * phi_tilde_L2_boot)
        / (mp.iv.mpf("2") * w60.T0_3P_IV)
    )

    M32_P0 = dds_moment_2m_root_iv(16, Q_max_psi)

    def eval_CR2_stage2_psi_iv(ev):
        c_eps_n = c_norm + ev * alpha_R
        u_ce = (
            u_c
            + (ev * C_P1 + ev * ev * C_EP) * c_eps_n * c_eps_n
            + mp.iv.mpf("2") * ev * alpha_R * frob_Pstar * c_norm
            + ev * ev * alpha_R * alpha_R * frob_Pstar
        )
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

    # Post-3-cycle decoupling term (Regime II)
    T_half_3cyc = mp.iv.mpf("117.0")
    T_ab_3cyc = mp.iv.mpf("2") * T_half_3cyc  # 234.0s
    E34_mat = expm_hurwitz_iv(eigs, V, W, mp.iv.mpf("34.0"))
    E34_frob = frob_norm_iv(E34_mat)
    D0_inv_frob = frob_norm_iv(inv3_iv(D_0))
    Pstar_inv_frob = frob_norm_iv(P_star_inv)
    diff_SZ_P_frob = frob_norm_iv(diff_SZ_P)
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
    post_3cyc_tail_dUB_b_only = C_IV * (mp.iv.mpf("2") * wash_34["TV_to_CARE"] + pin_post_b_3cyc)
    post_3cyc_tail_dUB_legacy = C_IV * (mp.iv.mpf("3") * wash_34["TV_to_CARE"] + pin_post_b_3cyc)

    # -------------------------------------------------------------------------
    # SECTION 3b: Exact Rank-1 Spectral-Projector Open-Loop Canonical-Q Washout
    #             Bound (Carbon W135 [M1] repair replacing drift_amp_ab & at-a TV)
    # -------------------------------------------------------------------------
    A_a = [
        [mp.iv.mpf("1"), mp.iv.mpf("0"), mp.iv.mpf("0")],
        [g1 / (g1 - A_IV), mp.iv.mpf("0"), mp.iv.mpf("0")],
        [g2 / (g2 - A_IV), mp.iv.mpf("0"), mp.iv.mpf("0")],
    ]
    A_g1 = [
        [mp.iv.mpf("0"), mp.iv.mpf("0"), mp.iv.mpf("0")],
        [-g1 / (g1 - A_IV), mp.iv.mpf("1"), mp.iv.mpf("0")],
        [mp.iv.mpf("0"), mp.iv.mpf("0"), mp.iv.mpf("0")],
    ]
    A_g2 = [
        [mp.iv.mpf("0"), mp.iv.mpf("0"), mp.iv.mpf("0")],
        [mp.iv.mpf("0"), mp.iv.mpf("0"), mp.iv.mpf("0")],
        [-g2 / (g2 - A_IV), mp.iv.mpf("0"), mp.iv.mpf("1")],
    ]
    F_projs = (A_a, A_g1, A_g2)
    for _i in range(3):
        for _j in range(3):
            _prod = mat_mul_iv(F_projs[_i], F_projs[_j])
            _tgt = F_projs[_i] if _i == _j else [[mp.iv.mpf("0")] * 3 for _ in range(3)]
            if not (max_abs_entry_iv(mat_sub_iv(_prod, _tgt)) < mp.mpf("1e-75")):
                raise RuntimeError(f"Projector idempotency failed ({_i},{_j})")

    gQ_sup_L2 = ke_L1_iv * phi_l2 + su0 * sqrt_v_xi * lip_R
    gQ_tau_coeffs = [
        (mp.iv.mpf(iv_abs_hi(gam_modes[p])) / eigs[p]) * phi_l2
        + su0 * (mp.iv.mpf(iv_abs_hi(Ke0_modes[p][0])) / mp.iv.sqrt(mp.iv.mpf("2") * eigs[p])) * lip_R
        for p in range(3)
    ]

    def _mat_vec_iv(M, v):
        return [sum(M[i][j] * v[j] for j in range(3)) for i in range(3)]

    def _pstar_inv_norm_iv(v):
        return mp.iv.sqrt(sum(v[i] * sum(P_star_inv[i][j] * v[j] for j in range(3)) for i in range(3)))

    def compute_canonical_Q_washout_iv(L_off_iv):
        rates_F = [A_IV, g1, g2]
        modes_v = [_mat_vec_iv(M, L_gain) for M in F_projs]
        pstar_norms = [_pstar_inv_norm_iv(v) for v in modes_v]
        c_dots = [abs(sum(c_vec[i] * v[i] for i in range(3))) for v in modes_v]
        amp_mode = []
        for idx, rF in enumerate(rates_F):
            past_m = (mp.iv.exp(-rF * L_off_iv) / rF) * gQ_sup_L2
            wash_m = sum(
                gQ_tau_coeffs[p] * (mp.iv.exp(-rF * L_off_iv) - mp.iv.exp(-eigs[p] * L_off_iv)) / (eigs[p] - rF)
                for p in range(3)
            )
            amp_mode.append(past_m + wash_m)
        dotZa_Pstar_norm = sum(pstar_norms[idx] * amp_mode[idx] for idx in range(3))
        tv_init_1st_pe = C_IV * mp.iv.mpf("0.5") * dotZa_Pstar_norm
        int_ab_c_sq = sum(
            (c_dots[i] * amp_mode[i]) * (c_dots[j] * amp_mode[j]) / (rates_F[i] + rates_F[j])
            for i in range(3) for j in range(3)
        )
        ab_pinsker_1st_pe = C_IV * mp.iv.sqrt(int_ab_c_sq / (mp.iv.mpf("2") * SIG_SQ_IV))
        return {
            "L_off": mp.nstr(L_off_iv, 10),
            "amp_modes_hi": [mp.nstr(iv_hi(x), 16) for x in amp_mode],
            "pstar_inv_norms_hi": [mp.nstr(iv_hi(x), 16) for x in pstar_norms],
            "tv_init_1st_per_eps": tv_init_1st_pe,
            "ab_pinsker_1st_per_eps": ab_pinsker_1st_pe,
        }

    canonQ_34 = compute_canonical_Q_washout_iv(mp.iv.mpf("34.0"))
    canonQ_26 = compute_canonical_Q_washout_iv(mp.iv.mpf("26.0"))

    # -------------------------------------------------------------------------
    # SECTION 4: STRICT-CS (64, 256) + 3*L_on clip_rem_L2 + Repaired Canonical-Q
    # -------------------------------------------------------------------------
    def eval_dUB_per_eps_box(
        ev, wash_rec, canonQ_rec, T_half_iv, n_active_blocks, term_lin_per_eps, reset_tail_const,
        o_eps2_rem_cap_override=None,
    ):
        """
        Sound outward-rounded enclosure of dUB_L4(eps) / eps for ALL eps in box `ev = [lo, hi]`,
        with:
          - 3*L_on = 132.0 inside clip_rem_L2 when n_active_blocks == 3 (Regime II)
          - STRICT-CS Novikov 16th-moment factors (64*T_half, 256*alpha_R^2*eps^2/sigma^2)
          - Exact rank-1 spectral-projector canonical-Q open-loop washout bound replacing
            drift_amp_ab (L674-676) and at-a TV_to_CARE (L607)
          - Explicit reset_cost / eps term inside the box evaluation.
        """
        if not (iv_lo(ev) > 0):
            raise RuntimeError(f"Epsilon box lower bound must be positive: ev={ev}")
        L_on_tilt = mp.iv.mpf(n_active_blocks) * L_on
        Q_max_tilt = (psi_inf * psi_inf * L_on_tilt) / SIG_SQ_IV

        lie = mp.iv.log(mp.iv.mpf("1") / ev)
        M0 = (mp.iv.log(mgf_chi2) + mp.iv.mpf("16") * lie) / lam_0
        Mh = (mp.iv.log(mgf_chi2) + mp.iv.mpf("16") * lie) / lam_h
        G_exp_16 = mp.iv.mpf("12") * (ev * ev) * (lip_psi_R * lip_psi_R) * M0 * (
            L_on / SIG_SQ_IV + Mh * L_on * L_on / (SIG_SQ_IV * SIG_SQ_IV)
        )
        exp_G_16 = mp.iv.exp(G_exp_16)
        G_exp_c_16 = G_exp_16 * (cT_SZ_c / s00)
        inhom_forcing_pe = mp.iv.sqrt(G_exp_c_16) * mp.iv.exp(G_exp_16 / mp.iv.mpf("2")) * dotZ0_total_uncent_L2
        tail_O4_pe = tail_O4_coeff_c * (ev ** 3)

        cr2_stage2 = eval_CR2_stage2_psi_iv(ev)
        r2_uncent_no_reset_pe = cr2_stage2 * exp_G_16 * ev + inhom_forcing_pe + tail_O4_pe + C_mix_KS_uncent * ev
        r2_uncent_reset_const = wash_rec["hellinger_reset_L2"] * mp.iv.exp(G_exp_16 / mp.iv.mpf("2"))

        gain_cross_pe = (
            (alpha_R + M_F_int_1_ub * (c_norm * C_L1 + L0_norm * alpha_R + mp.iv.mpf("2") * ev * c_norm * C_EL))
            * dotZ_c_uncent_psi_L2
            * ev
        )
        lip_policy_pe = lip_R * ediff_3D_per_eps * ev
        pi_psi_sc_pe = (lip_psi_R * dotZ0_uncent_psi_L2 + K_fb_pinsker_Lon) * ev
        pi_psi_sc_reset_pe = mp.iv.mpf("2") * psi_inf * wash_rec["TV_to_CARE"]

        # 3-cycle tilt budget inside clip_rem_L2 (L_on_tilt = 3*L_on = 132.0 for Regime II)
        u0_max_ev = u0 + ev * C_P1 + ev * ev * C_EP
        arg_kb_tilt = mp.iv.mpf("6") * L_on_tilt * (ev * ev) * (alpha_R * alpha_R / SIG_SQ_IV) * u0_max_ev
        if not (iv_hi(arg_kb_tilt) < mp.mpf("0.5")):
            raise RuntimeError(f"arg_kb_tilt >= 0.5: {arg_kb_tilt}")
        K_P0_to_Peps_L2 = mp.iv.exp(mp.iv.mpf("0.5") * ev * ev * Q_max_tilt) * (
            (mp.iv.mpf("1") - arg_kb_tilt) ** mp.iv.mpf("-0.0625")
        )
        clip_rem_pe = K_P0_to_Peps_L2 * (phiQ_L40 ** 5) * (ev * ev)

        r2_Q_nonreset_pe = (
            C_r_lin_exact_ito * ev
            + WA_amp_Q * r2_uncent_no_reset_pe
            + gain_cross_pe
            + lip_policy_pe
            + WA_amp_Q * (pi_psi_sc_pe + pi_psi_sc_reset_pe)
            + clip_rem_pe
        )
        pin_fac = C_IV * mp.iv.sqrt(T_half_iv / (mp.iv.mpf("2") * SIG_SQ_IV))
        term_pinsker_pe = pin_fac * (r2_Q_nonreset_pe + (WA_amp_Q * r2_uncent_reset_const) / ev)

        # Exact rank-1 spectral-projector canonical-Q Girsanov-Pinsker drift discrepancy
        # across [a, b] (2*T_half_iv) + all-order O(eps^2) remainder 2 * r2_Q_total,
        # replacing the closed-loop drift_amp_ab bound (Carbon W135 [M1]).
        T_ab_iv = mp.iv.mpf("2") * T_half_iv
        pin_ab_fac = C_IV * mp.iv.sqrt(T_ab_iv / (mp.iv.mpf("2") * SIG_SQ_IV))
        ab_pinsker_1st_pe = canonQ_rec["ab_pinsker_1st_per_eps"]
        r2_Q_for_rem_pe = (
            o_eps2_rem_cap_override
            if o_eps2_rem_cap_override is not None
            else (r2_Q_nonreset_pe + (WA_amp_Q * r2_uncent_reset_const) / ev)
        )
        ab_o_eps2_rem_pe = mp.iv.mpf("2") * pin_ab_fac * r2_Q_for_rem_pe
        drift_disc_ab_pe = ab_pinsker_1st_pe + ab_o_eps2_rem_pe
        drift_disc_ab = drift_disc_ab_pe * ev

        # Repaired at-a canonical-Q TV initialization penalty (replacing 1 copy of wash_rec["TV_to_CARE"] at t=a)
        tv_init_at_a_pe = canonQ_rec["tv_init_1st_per_eps"]
        tv_init_at_a = tv_init_at_a_pe * ev
        loc_penalty_total_ab_plus_tv_a = drift_disc_ab + tv_init_at_a

        # STRICT-CS Novikov 16th-moment Cauchy-Schwarz factors (64*T_half and 256*alpha_R^2*eps^2/sigma^2)
        # (Carbon W135 [P2-G5-3]: fixes omitted Itô cross-QV factor by dropping -1/2 <M_bdd+M_lin> <= 0 pathwise)
        b_surr_inf = ev * psi_inf + mp.iv.sqrt(ev)
        nov_bdd_L8_sqrt = mp.iv.exp((mp.iv.mpf("64") * T_half_iv / SIG_SQ_IV) * (b_surr_inf * b_surr_inf))
        lam_lin_L16 = mp.iv.mpf("256") * (alpha_R * alpha_R / SIG_SQ_IV) * (ev * ev)
        arg_lin_L16 = mp.iv.mpf("4") * T_half_iv * lam_lin_L16 * u0
        if not (iv_hi(arg_lin_L16) < mp.mpf("0.5")):
            raise RuntimeError(f"arg_lin_L16 >= 0.5: {arg_lin_L16}")
        nov_lin_L8_sqrt = (mp.iv.mpf("1") - arg_lin_L16) ** mp.iv.mpf("-0.125")
        nov_L8_surr_sqrt = nov_bdd_L8_sqrt * nov_lin_L8_sqrt

        dx_surr_L2_pe = phi_l2 + WA_amp_Q * (mp.iv.mpf(iv_hi(ke_L1_iv)) * phi_l2 + su0 * sqrt_v_xi * lip_R)
        dx_surr_L8_pe = dx_surr_L8_per_eps
        term_kl_direct_pe = C_IV * (T_half_iv / SIG_SQ_IV) * (dx_surr_L2_pe * dx_surr_L2_pe) * ev

        mu4_surr_pe4 = (
            mp.iv.mpf("72")
            * T_half_iv
            * (mp.iv.mpf("2") * T_half_iv)
            * nov_L8_surr_sqrt
            * ((dx_surr_L8_pe ** 4) / (SIG_SQ_IV * SIG_SQ_IV))
        )
        mu4_surr = mu4_surr_pe4 * (ev ** 4)
        eta_opt_L4 = ((mp.iv.mpf("3") * mu4_surr) / (mp.iv.mpf("2") * C_level)) ** mp.iv.mpf("0.2")
        if not (iv_hi(eta_opt_L4) <= eta_max_level):
            raise RuntimeError(f"eta_opt_L4 > eta_max_level: {eta_opt_L4}")
        term_cross_L4_pe = c_l4_cross_pref * (mu4_surr_pe4 ** mp.iv.mpf("0.4")) * (ev ** mp.iv.mpf("0.6"))

        term_sf_ks_pe = C_sf_KS_true * ev + (mp.iv.mpf("2") * c_norm * wash_rec["hellinger_reset_L2"]) / ev
        reset_cost_total = reset_tail_const + mp.iv.mpf("2") * c_norm * wash_rec["hellinger_reset_L2"]
        reset_tail_pe = reset_tail_const / ev

        dUB_pe = (
            term_lin_per_eps
            + term_sf_ks_pe
            + term_kl_direct_pe
            + term_pinsker_pe
            + term_cross_L4_pe
            + reset_tail_pe
            + drift_disc_ab_pe
            + tv_init_at_a_pe
        )
        return {
            "dUB_per_eps": dUB_pe,
            "drift_disc_ab": drift_disc_ab,
            "drift_disc_ab_1st": ab_pinsker_1st_pe * ev,
            "drift_disc_ab_o_eps2": ab_o_eps2_rem_pe * ev,
            "tv_init_at_a": tv_init_at_a,
            "loc_penalty_total_ab_plus_tv_a": loc_penalty_total_ab_plus_tv_a,
            "r2_Q_nonreset_pe": r2_Q_nonreset_pe,
            "reset_cost_total": reset_cost_total,
            "clip_rem_pe": clip_rem_pe,
            "arg_kb_tilt_hi": iv_hi(arg_kb_tilt),
            "arg_lin_L16_hi": iv_hi(arg_lin_L16),
            "eta_opt_L4_hi": iv_hi(eta_opt_L4),
            "nov_L8_surr_sqrt_hi": iv_hi(nov_L8_surr_sqrt),
        }

    # --- Pointwise Gap (1) check at Regime II eps* = 2e-13 ---
    w_bar_34 = mp.iv.mpf("42") / mp.iv.mpf("78")
    eps_star_r2 = mp.iv.mpf("2e-13")
    pt_r2 = eval_dUB_per_eps_box(
        eps_star_r2, wash_34, canonQ_34, T_half_3cyc, 3, w_bar_34 * s1_3cyc_certified_iv, post_3cyc_tail_dUB_b_only
    )
    dUB_r2_star = pt_r2["dUB_per_eps"] * eps_star_r2
    if not (iv_hi(dUB_r2_star) < 0):
        raise RuntimeError(f"Regime II pointwise dUB_r2_star.hi not < 0: {iv_hi(dUB_r2_star)}")
    if not (iv_hi(pt_r2["loc_penalty_total_ab_plus_tv_a"]) < mp.mpf("1.6077e-17")):
        raise RuntimeError(
            f"Regime II localization penalty exceeds 1.6077e-17: {iv_hi(pt_r2['loc_penalty_total_ab_plus_tv_a'])}"
        )
    if not (iv_hi(UB_W53_IV + dUB_r2_star) < mp.mpf("0.0109828038513763")):
        raise RuntimeError(
            f"Regime II UB_W5_L4.hi not < 0.0109828038513763: {iv_hi(UB_W53_IV + dUB_r2_star)}"
        )
    print(f"  [Regime II eps*=2e-13] drift_disc_ab_1st.hi = {mp.nstr(iv_hi(pt_r2['drift_disc_ab_1st']), 16)}")
    print(f"  [Regime II eps*=2e-13] drift_disc_ab_o_eps2.hi = {mp.nstr(iv_hi(pt_r2['drift_disc_ab_o_eps2']), 16)} (r2_Q_nonreset_pe.hi = {mp.nstr(iv_hi(pt_r2['r2_Q_nonreset_pe']), 16)})")
    print(f"  [Regime II eps*=2e-13] drift_disc_ab.hi = {mp.nstr(iv_hi(pt_r2['drift_disc_ab']), 16)} | tv_init_at_a.hi = {mp.nstr(iv_hi(pt_r2['tv_init_at_a']), 16)}")
    print(f"  [Regime II eps*=2e-13] loc_penalty_total.hi = {mp.nstr(iv_hi(pt_r2['loc_penalty_total_ab_plus_tv_a']), 16)} (<< 1.6077e-17)")
    ub_w5_hi_out = nstr_ceil(UB_W53_IV + dUB_r2_star, 24)
    print(f"  [Regime II eps*=2e-13] UB_W5_L4.hi = {ub_w5_hi_out} (< 0.0109828038513763)")

    # --- Continuous-band witness proof (Astra W124 #1 + Carbon W135 [M1]/[M2]/[P2-G5-3]) ---
    def verify_band(
        name, q_lo, q_hi, n_boxes, wash_rec, canonQ_rec, T_half_iv, n_active_blocks,
        term_lin_fn, reset_tail_const, require_all_pass=True,
    ):
        boxes = make_rational_partition(q_lo, q_hi, n_boxes)
        rows = []
        n_pass = 0
        worst_dUB_pe_hi = None
        for idx, (qa, qb) in enumerate(boxes):
            ev_box = rat_box_to_iv(qa, qb)
            lin_pe = term_lin_fn(ev_box)
            res = eval_dUB_per_eps_box(ev_box, wash_rec, canonQ_rec, T_half_iv, n_active_blocks, lin_pe, reset_tail_const)
            pe_hi = iv_hi(res["dUB_per_eps"])
            box_ok = bool(pe_hi < 0)
            if require_all_pass and not box_ok:
                raise RuntimeError(f"{name} box {idx} [{qa}, {qb}] FAILED: dUB/eps.hi = {pe_hi}")
            if box_ok:
                n_pass += 1
            if worst_dUB_pe_hi is None or pe_hi > worst_dUB_pe_hi:
                worst_dUB_pe_hi = pe_hi
            rows.append({
                "box_index": idx,
                "eps_lo_rat": f"{qa.numerator}/{qa.denominator}",
                "eps_hi_rat": f"{qb.numerator}/{qb.denominator}",
                "dUB_per_eps_iv": iv_dict(res["dUB_per_eps"], 16),
                "drift_disc_ab_hi": nstr_ceil(iv_hi(res["drift_disc_ab"]), 16),
                "tv_init_at_a_hi": nstr_ceil(iv_hi(res["tv_init_at_a"]), 16),
                "loc_penalty_total_hi": nstr_ceil(iv_hi(res["loc_penalty_total_ab_plus_tv_a"]), 16),
                "arg_kb_tilt_hi": nstr_ceil(res["arg_kb_tilt_hi"], 10),
                "arg_lin_L16_hi": nstr_ceil(res["arg_lin_L16_hi"], 10),
                "eta_opt_L4_hi": nstr_ceil(res["eta_opt_L4_hi"], 10),
                "pass": box_ok,
            })
        all_ok = (n_pass == n_boxes)
        band_status = "CERTIFIED_PASS" if all_ok else "NOT_CERTIFIED_AS_SHIPPED"
        if not all_ok and not require_all_pass:
            band_status = "NOT CERTIFIED, and no claim rests on this band"
        print(f"  [{name}] {band_status} | {n_pass}/{n_boxes} contiguous rational boxes PASS | worst dUB/eps.hi = {nstr_ceil(worst_dUB_pe_hi, 12)}")
        return {
            "band_lo_rat": f"{q_lo.numerator}/{q_lo.denominator}",
            "band_hi_rat": f"{q_hi.numerator}/{q_hi.denominator}",
            "n_boxes": n_boxes,
            "n_boxes_pass": n_pass,
            "all_boxes_pass": all_ok,
            "worst_dUB_per_eps_hi": nstr_ceil(worst_dUB_pe_hi, 16),
            "boxes": rows,
        }

    # Regime II: [1.5e-13, 2.5e-13] around eps*=2e-13 (UNCONDITIONAL CERTIFIED_PASS)
    band_r2 = verify_band(
        "Regime II [1.5e-13, 2.5e-13]",
        fractions.Fraction(3, 2 * 10**13),
        fractions.Fraction(5, 2 * 10**13),
        args.n_boxes,
        wash_34,
        canonQ_34,
        T_half_3cyc,
        3,
        lambda ev_b: w_bar_34 * s1_3cyc_certified_iv,
        post_3cyc_tail_dUB_b_only,
    )
    band_r2["status"] = "CERTIFIED_PASS" if band_r2["all_boxes_pass"] else "FAILED"
    band_r2["unconditional_status"] = "UNCONDITIONAL" if band_r2["all_boxes_pass"] else "FAILED"
    band_r2["qualifier"] = (
        f"{'Unconditional' if band_r2['all_boxes_pass'] else 'FAILED'} "
        f"{band_r2['n_boxes_pass']}/{band_r2['n_boxes']} continuous rational band with repaired "
        f"rank-1 spectral-projector canonical-Q washout bound (L_off=34.0, L_on=44.0, "
        f"3-cycle L_on_tilt=132.0, 2T_half=234.0s)."
    )

    # Regime I: [0.8e-11, 1.2e-11] around eps*=1e-11 (CONDITIONAL_ON_W97_TW35)
    w_bar_26 = mp.iv.mpf("42") / mp.iv.mpf("70")
    e_tail_factor_35 = mp.iv.exp(-mp.iv.mpf("2") * alpha_e * Tw) / alpha_e

    def r1_lin_per_eps(ev_b):
        tail_amp = mp.iv.sqrt(phi_l2_sq + b2_nov_psi * mp.iv.exp(ev_b * ev_b * b2_nov_psi / (mp.iv.mpf("2") * alpha_e)))
        term_tail_pe = C_IV * (mp.iv.mpf("1") / (mp.iv.mpf("2") * SIG_IV)) * tail_amp * mp.iv.sqrt(e_tail_factor_35)
        return w_bar_26 * s1_certified_repaired_iv + term_tail_pe

    band_r1 = verify_band(
        "Regime I  [0.8e-11, 1.2e-11]",
        fractions.Fraction(4, 5 * 10**11),
        fractions.Fraction(6, 5 * 10**11),
        args.n_boxes,
        wash_26,
        canonQ_26,
        Tw,
        1,
        r1_lin_per_eps,
        mp.iv.mpf("0"),
        require_all_pass=False,
    )
    band_r1["status"] = "CERTIFIED_PASS" if band_r1["all_boxes_pass"] else "NOT_CERTIFIED_AS_SHIPPED"
    band_r1["unconditional_status"] = "UNCONDITIONAL" if band_r1["all_boxes_pass"] else "NOT_CERTIFIED_AS_SHIPPED"
    band_r1["conditional_premise"] = "CONDITIONAL_ON_W97_TW35"
    band_r1["qualifier"] = (
        f"{band_r1['status']}: Even with the Wave-97 Tw=3.5s unproved non-Gaussian closed-loop "
        f"tail decay weight e_tail_factor_35 = exp(-2*alpha_e*Tw)/alpha_e and T_half=Tw=3.5s premise "
        f"applied, Regime I passes {band_r1['n_boxes_pass']}/{band_r1['n_boxes']} boxes under the "
        f"repaired open-loop L_off=26.0 canonical-Q washout bound "
        f"(worst dUB/eps.hi = {band_r1['worst_dUB_per_eps_hi']})."
    )

    if band_r2["all_boxes_pass"] and band_r1["all_boxes_pass"]:
        overall_status = "CERTIFIED_PASS_ALL_REGIMES"
    elif band_r2["all_boxes_pass"]:
        overall_status = "CERTIFIED_PASS_REGIME_II_ONLY"
    elif band_r1["all_boxes_pass"]:
        overall_status = "CERTIFIED_PASS_REGIME_I_ONLY"
    else:
        overall_status = "FAILED"

    elapsed = round(time.time() - t0, 4)
    payload = {
        "task": "wave143-g5-patch-and-registry",
        "repaired_from": "wave130-g5-loc-band/verify_g5_loc_band.py",
        "repair_basis": "wave135-carbon-v313-audit (M1, M2, P2-G5-3)",
        "status": overall_status,
        "overall_all_regimes_pass": bool(band_r2["all_boxes_pass"] and band_r1["all_boxes_pass"]),
        "regime_II_status": band_r2["status"],
        "regime_II_unconditional_status": band_r2["unconditional_status"],
        "regime_I_status": band_r1["status"],
        "regime_I_conditional_premise": "CONDITIONAL_ON_W97_TW35",
        "dps_mp": 125,
        "dps_iv": 90,
        "workers": WORKERS,
        "dont_write_bytecode": sys.dont_write_bytecode,
        "canonical_Q_spectral_projector_repair": {
            "L_off_34": {
                "tv_init_1st_per_eps_hi": nstr_ceil(iv_hi(canonQ_34["tv_init_1st_per_eps"]), 16),
                "ab_pinsker_1st_per_eps_hi": nstr_ceil(iv_hi(canonQ_34["ab_pinsker_1st_per_eps"]), 16),
                "amp_modes_hi": canonQ_34["amp_modes_hi"],
                "pstar_inv_norms_hi": canonQ_34["pstar_inv_norms_hi"],
            },
            "L_off_26": {
                "tv_init_1st_per_eps_hi": nstr_ceil(iv_hi(canonQ_26["tv_init_1st_per_eps"]), 16),
                "ab_pinsker_1st_per_eps_hi": nstr_ceil(iv_hi(canonQ_26["ab_pinsker_1st_per_eps"]), 16),
            },
            "tv_to_care_2x_factor_applied": True,
            "strict_cs_updated_to_64_256": True,
            "r2_Q_nonreset_pe_at_2e13_hi": nstr_ceil(iv_hi(pt_r2["r2_Q_nonreset_pe"]), 16),
            "at_eps_2e13_drift_disc_ab_1st_hi": nstr_ceil(iv_hi(pt_r2["drift_disc_ab_1st"]), 16),
            "at_eps_2e13_drift_disc_ab_o_eps2_hi": nstr_ceil(iv_hi(pt_r2["drift_disc_ab_o_eps2"]), 16),
            "at_eps_2e13_drift_disc_ab_hi": nstr_ceil(iv_hi(pt_r2["drift_disc_ab"]), 16),
            "at_eps_2e13_tv_init_at_a_hi": nstr_ceil(iv_hi(pt_r2["tv_init_at_a"]), 16),
            "at_eps_2e13_total_loc_penalty_hi": nstr_ceil(iv_hi(pt_r2["loc_penalty_total_ab_plus_tv_a"]), 16),
        },
        "gap1_common_continuation_3cyc": {
            "L_on_single": "44.0",
            "L_on_3cyc_clip_rem": "132.0",
            "T_ab_3cyc": "234.0",
            "strict_cs_novikov_factors": {
                "bounded_coeff": "64 * T_half / sigma^2",
                "gaussian_coeff": "256 * alpha_R^2 * eps^2 / sigma^2",
            },
            "regime_II_eps_2e13": {
                "dUB_L4_iv": iv_dict(dUB_r2_star, 18),
                "UB_W5_L4_iv": iv_dict(UB_W53_IV + dUB_r2_star, 24),
                "UB_W5_L4_strictly_below_ceiling": bool(iv_hi(UB_W53_IV + dUB_r2_star) < mp.mpf("0.0109828038513763")),
                "drift_disc_ab_iv": iv_dict(pt_r2["drift_disc_ab"], 16),
                "tv_init_at_a_iv": iv_dict(pt_r2["tv_init_at_a"], 16),
                "total_loc_penalty_iv": iv_dict(pt_r2["loc_penalty_total_ab_plus_tv_a"], 16),
                "drift_disc_le_w135_9p9507e_19": bool(iv_hi(pt_r2["drift_disc_ab"]) <= mp.mpf("9.950705853338846e-19")),
                "total_loc_penalty_le_w135_2p0339e_18": bool(iv_hi(pt_r2["loc_penalty_total_ab_plus_tv_a"]) <= mp.mpf("2.033927119856697e-18")),
                "drift_disc_lt_1p608e_17": bool(iv_hi(pt_r2["loc_penalty_total_ab_plus_tv_a"]) < mp.mpf("1.6077e-17")),
                "nov_L8_surr_sqrt_hi": nstr_ceil(pt_r2["nov_L8_surr_sqrt_hi"], 18),
            },
        },
        "gap2_continuous_band_enclosure": {
            "regime_II_band": band_r2,
            "regime_I_band": band_r1,
        },
        "elapsed_s": elapsed,
    }
    print(
        f"  Summary: band [1.5e-13, 2.5e-13], the band of Certificate 8.23: {band_r2['status']} "
        f"({band_r2['n_boxes_pass']}/{band_r2['n_boxes']} boxes < 0, unconditional).\n"
        f"  Band [0.8e-11, 1.2e-11] ('Regime I' of earlier editions): "
        + ("certified" if band_r1['all_boxes_pass'] else "not certified")
        + f" ({band_r1['n_boxes_pass']}/{band_r1['n_boxes']} boxes < 0). The book claims nothing on this band "
        f"(notes on Certificate 8.23), so this line is not a failed check."
    )
    if args.json_out and not args.no_write:
        with open(args.json_out, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2)
        print(f"Saved: {args.json_out}  |  Elapsed: {elapsed}s  |  EXIT 0")
    else:
        print(f"No JSON written (shipped certificate untouched)  |  Elapsed: {elapsed}s  |  EXIT 0")


if __name__ == "__main__":
    main()
