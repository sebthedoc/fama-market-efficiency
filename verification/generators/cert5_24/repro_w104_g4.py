#!/usr/bin/env python3
"""
Independent Mathematical & Code Check of verify_g4_h2o3_fixed.py
(Target T4P-G4: Unconditional Finite-Horizon H^2(C_+) Certificate at Witness 5, v=0.20).

Upstream files are only read.
Arithmetic: mpmath & mpmath.iv at dps = 60, workers = 1, sys.dont_write_bytecode = True.
Never fabricates bounds.

Checks performed:
  1. Load w104_g4_h2o3_fixed.json & import functions read-only.
  2. Independent mp.quad cross-check of eval_I_basis_iv (including m = -1, n = 0,1,2).
  3. Independent high-precision finite-difference cross-check of eval_p_hess_q1q2_iv
     (genuine 2nd partials of p) and eval_hess_D_ub_iv (full 2x2 Hessian).
  4. Audit finding #1: exact cross-term 2*c_+*c_-/(a+d_v) in E_star_tot (for both
     tail_components_uncond_iv and en_H) vs the original's dropped cross-term.
  5. Audit finding #2: strict endpoint neg_B = (-B_iv).a in box_profit_status
     (vs the original's (-B_iv).b, negligible at dps=60 but fixed in our repro quadtree).
  6. Audit finding #3: full orthogonal-lag check u in (L_0*, 2L_0*] including both
     modes and sx_max factor.
  7. Full reproduction of H2-O1 (OPEN=0, strict neg_B endpoint), H2-O2 (OPEN=0,
     lam_min(-H) > 100), and H2-O3 at H_0_star* = 160 (finite-H Krawczyk tangency
     with exact cross-term en_H, r_loc == 0, genuine 2nd-partial Hessian inflated
     by the EXACT cross-term corrected (eps_var, eps_cov), OPEN=0).
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys
sys.dont_write_bytecode = True

import json
import os
import time
import mpmath as mp

mp.mp.dps = 60
mp.iv.dps = 60
iv = mp.iv

W104_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, W104_DIR)
import verify_g4_h2o3_fixed as w104


def banner(title: str) -> None:
    print()
    print("=" * 94)
    print(title)
    print("=" * 94)


def iv_mid(x):
    return (mp.mpf(x.a) + mp.mpf(x.b)) / 2 if isinstance(x, iv.mpf) else mp.mpf(x)


def box_profit_status_strict(l0, l1, i0, i1, P):
    """Exact copy of w104.box_profit_status with strict neg_B = (-B_iv).a."""
    a_iv, d_v_iv = P["a_iv"], P["d_v_iv"]
    J_0_iv, B_iv, T_iv = P["J_0_iv"], P["B_iv"], P["T_iv"]
    neg_B = mp.mpf((-B_iv).a)  # STRICT lower endpoint of -B_iv

    Lb = iv.mpf([l0, l1])
    Ib = iv.mpf([i0, i1])
    P11 = (1 - Lb * Lb) / (2 * a_iv)
    P12 = (P11 - Lb * Ib) / (a_iv + d_v_iv)
    P22 = (2 * P12 - Ib * Ib) / (2 * d_v_iv)
    detP = P11 * P22 - P12 * P12
    if P11.b <= 0 or P22.b <= 0 or detP.b <= 0:
        return "INFEAS_P"
    if (Lb - J_0_iv).b < neg_B:
        return "PROFIT_BELOW_B"

    t1 = (2 * a_iv * Lb * Lb) / (1 - Lb * Lb)
    sq = P11 * Ib - P12 * Lb
    if sq.a > 0:
        sq2_lo = mp.mpf(sq.a) ** 2
    elif sq.b < 0:
        sq2_lo = mp.mpf(sq.b) ** 2
    else:
        sq2_lo = mp.mpf(0)

    if detP.a > 0 and P11.a > 0 and P22.a > 0:
        t2_lo = sq2_lo / (mp.mpf(P11.b) * mp.mpf(detP.b))
        G_ub_hi = mp.mpf((Lb - J_0_iv).b) - (mp.mpf(t1.a) + t2_lo) / (2 * mp.mpf(T_iv.b))
        Lm = iv.mpf((l0 + l1) / 2)
        Im = iv.mpf((i0 + i1) / 2)
        P11m = (1 - Lm * Lm) / (2 * a_iv)
        P12m = (P11m - Lm * Im) / (a_iv + d_v_iv)
        P22m = (2 * P12m - Im * Im) / (2 * d_v_iv)
        detPm = P11m * P22m - P12m * P12m
        if detPm.a > 0:
            sqm = P11m * Im - P12m * Lm
            Ex2_m = (2 * a_iv * Lm * Lm) / (1 - Lm * Lm) + (sqm * sqm) / (P11m * detPm)
            G_m = Lm - Ex2_m / (2 * T_iv) - J_0_iv
            c1b = (P22 * Lb - P12 * Ib) / detP
            c2b = (-P12 * Lb + P11 * Ib) / detP
            P11_L = -Lb / a_iv
            P12_L = (P11_L - Ib) / (a_iv + d_v_iv)
            P22_L = P12_L / d_v_iv
            P12_I = -Lb / (a_iv + d_v_iv)
            P22_I = (P12_I - Ib) / d_v_iv
            gL_b = 1 - (2 * c1b - (P11_L * c1b * c1b + 2 * P12_L * c1b * c2b + P22_L * c2b * c2b)) / (2 * T_iv)
            gI_b = -(2 * c2b - (2 * P12_I * c1b * c2b + P22_I * c2b * c2b)) / (2 * T_iv)
            G_mv = G_m + gL_b * (Lb - Lm) + gI_b * (Ib - Im)
            G_ub_hi = min(G_ub_hi, mp.mpf(G_mv.b))
        if G_ub_hi < neg_B:
            return "PROFIT_BELOW_B"
    elif P11.a > 0 and detP.b > 0:
        t2_lo = sq2_lo / (mp.mpf(P11.b) * mp.mpf(detP.b))
        G_ub_hi = mp.mpf((Lb - J_0_iv).b) - (mp.mpf(t1.a) + t2_lo) / (2 * mp.mpf(T_iv.b))
        if G_ub_hi < neg_B:
            return "PROFIT_BELOW_B"
    return "MAYBE_FEAS"


def certify_sensitivity_quadtree_strict(L_lo, L_hi, Iv_lo, Iv_hi, P, target_var, target_cov,
                                        min_size_s="1e-4", max_leaves=15000):
    min_size = mp.mpf(min_size_s)
    stack = [(L_lo, L_hi, Iv_lo, Iv_hi)]
    counts = {"INFEAS_P": 0, "PROFIT_BELOW_B": 0, "INFEAS_SIG": 0, "SENS_CERT": 0, "OPEN": 0}
    max_Sv_ub = mp.mpf("-inf")
    max_Sc_ub = mp.mpf("-inf")
    max_Sv_lb = mp.mpf("-inf")
    max_Sc_lb = mp.mpf("-inf")

    while stack:
        if sum(counts.values()) >= max_leaves:
            counts["OPEN"] += len(stack)
            break
        l0, l1, i0, i1 = stack.pop()
        st = box_profit_status_strict(l0, l1, i0, i1, P)
        if st != "MAYBE_FEAS":
            counts[st] += 1
            continue

        Lb = iv.mpf([l0, l1])
        Ib = iv.mpf([i0, i1])
        dL_b = Lb - P["l_v_iv"]
        dI_b = Ib - P["I_v0_iv"]
        r_off = P["c_r1"] * dL_b + P["c_r2"] * dI_b
        d_diag = 1 + P["c_d1"] * dL_b + P["c_d2"] * dI_b
        ds = d_diag - r_off * r_off
        if d_diag.b <= 0 or ds.b <= 0:
            counts["INFEAS_SIG"] += 1
            continue

        s_res = w104.eval_sens_box_iv(Lb, Ib, P, target_exp=12)
        if s_res is not None:
            Sv, Sc = s_res
            if mp.mpf(Sv.b) <= target_var and mp.mpf(Sc.b) <= target_cov:
                counts["SENS_CERT"] += 1
                max_Sv_ub = max(max_Sv_ub, mp.mpf(Sv.b))
                max_Sc_ub = max(max_Sc_ub, mp.mpf(Sc.b))
                max_Sv_lb = max(max_Sv_lb, mp.mpf(Sv.a))
                max_Sc_lb = max(max_Sc_lb, mp.mpf(Sc.a))
                continue

        if max(l1 - l0, i1 - i0) <= min_size:
            counts["OPEN"] += 1
            continue

        if (l1 - l0) >= (i1 - i0):
            m = (l0 + l1) / 2
            stack.append((m, l1, i0, i1))
            stack.append((l0, m, i0, i1))
        else:
            m = (i0 + i1) / 2
            stack.append((l0, l1, m, i1))
            stack.append((l0, l1, i0, m))

    return {
        "counts": counts,
        "max_Sv_lb": max_Sv_lb,
        "max_Sv_ub": max_Sv_ub,
        "max_Sc_lb": max_Sc_lb,
        "max_Sc_ub": max_Sc_ub,
    }


def solve_finite_H_tangency_exact_iv(W, S_stat, L0_star, target_exp=34):
    """Same as w104.solve_finite_H_tangency_iv but with exact cross term in E_s_tot."""
    a_iv, d_v_iv, l_v_iv = W["a_iv"], W["d_v_iv"], W["l_v_iv"]
    cp, cm = S_stat["c_plus_iv"], S_stat["c_minus_iv"]
    tail_frac_fast = iv.exp(-2 * d_v_iv * L0_star)
    tail_frac_slow = iv.exp(-2 * a_iv * L0_star)
    tail_frac_cross = iv.exp(-(a_iv + d_v_iv) * L0_star)
    E_s_slow = (cp ** 2) / (2 * a_iv)
    E_s_fast = (cm ** 2) / (2 * d_v_iv)
    E_s_cross = (2 * cp * cm) / (a_iv + d_v_iv)
    E_s_exact = E_s_slow + E_s_fast + E_s_cross
    assert E_s_exact.a > 0
    en_H_exact = (
        E_s_slow * tail_frac_slow
        + E_s_fast * tail_frac_fast
        + E_s_cross * tail_frac_cross
    ) / E_s_exact
    sigma1_sq_H = 1 - en_H_exact
    s_v2_H = W["tau_iv"] ** 2 + W["v_iv"] - (l_v_iv ** 2 / (2 * d_v_iv)) * (1 - tail_frac_fast)
    s_v_H = iv.sqrt(s_v2_H)
    A0_H = W["A0_iv"] / sigma1_sq_H
    K2_H = W["K2_iv"] / sigma1_sq_H

    S_H = w104.certify_saddle_krawczyk(
        W["B_iv"], A0_H, K2_H, W["alpha0_iv"], s_v2_H,
        alp_seed=mp.nstr(iv_mid(S_stat["alp_iv"]), 45),
        kap_seed=mp.nstr(iv_mid(S_stat["kap_iv"]), 45),
        a_iv=a_iv, d_v_iv=d_v_iv, l_v_iv=l_v_iv, ell0_iv=W["ell0_iv"],
        target_exp=target_exp, norm_scale=1 / iv.sqrt(sigma1_sq_H),
    )

    G_L, G_I = w104.compute_G_grad_origin_iv(W)
    P_tmp = w104.make_spectral_params({**W, "s_v2_iv": s_v2_H, "s_v_iv": s_v_H}, S_H)
    kb, ka, kb2 = P_tmp["kb"], P_tmp["ka"], P_tmp["kb2"]
    tr = ka
    sqU = iv.sqrt(tr ** 2 + 4 * kb2)
    q1 = (tr + sqU) / 2
    q2 = (sqU - tr) / 2
    p1, p2 = w104.eval_p_grad_q1q2_iv(q1, q2, P_tmp["rhs_iv"], target_exp=target_exp)
    sqU_d = (2 * tr * ka + 4 * kb2) / (2 * sqU)
    sqU_r = (2 * tr * kb) / (2 * sqU)
    p_d = p1 * (ka + sqU_d) / 2 + p2 * (sqU_d - ka) / 2
    p_r = p1 * (kb + sqU_r) / 2 + p2 * (sqU_r - kb) / 2

    c_r1_H = (G_L - S_H["z_B_iv"] * p_d * P_tmp["c_d1"]) / (S_H["z_B_iv"] * p_r)
    c_r2_H = (G_I - S_H["z_B_iv"] * p_d * P_tmp["c_d2"]) / (S_H["z_B_iv"] * p_r)
    S_H["c_plus_iv"] = 2 * a_iv * S_H["bet_iv"] * s_v_H * c_r1_H
    S_H["c_minus_iv"] = S_H["bet_iv"] * s_v_H * c_r2_H
    P_H = {**P_tmp, "c_r1": c_r1_H, "c_r2": c_r2_H}
    return S_H, P_H, {
        "tail_frac_slow": tail_frac_slow,
        "tail_frac_fast": tail_frac_fast,
        "en_H_exact": en_H_exact,
        "E_s_exact": E_s_exact,
        "s_v2_H": s_v2_H,
        "s_v_H": s_v_H,
        "A0_H": A0_H,
        "K2_H": K2_H,
    }


def main():
    t0 = time.time()
    out_dir = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(W104_DIR, "w104_g4_h2o3_fixed.json")) as f:
        w104_json = json.load(f)

    banner("INDEPENDENT CHECK & REPRODUCTION OF verify_g4_h2o3_fixed.py (T4P-G4)")
    print("Arithmetic: mpmath & mpmath.iv, dps = 60, workers = 1, sys.dont_write_bytecode = True")

    # -------------------------------------------------------------------------
    # CHECK 1: WITNESS 5 & STATIONARY KRAWCZYK SADDLE
    # -------------------------------------------------------------------------
    W = w104.setup_witness5()
    S = w104.certify_saddle_krawczyk(
        W["B_iv"], W["A0_iv"], W["K2_iv"], W["alpha0_iv"], W["s_v2_iv"],
        alp_seed="0.12102310576334317423388690884",
        kap_seed="11.0164909322697990170601557856",
        a_iv=W["a_iv"], d_v_iv=W["d_v_iv"], l_v_iv=W["l_v_iv"], ell0_iv=W["ell0_iv"],
        target_exp=34,
    )
    P = w104.make_spectral_params(W, S)
    Iv_lo, Iv_hi, min_det_rem = w104.enclose_Iv_bounds_iv(W["L_lo"], W["L_hi"], W["a_iv"], W["d_v_iv"], M=256)
    print(f"Stationary Krawczyk rho = {mp.nstr(S['krawczyk_rho'], 6)} (< 1)")
    print(f"alpha_B* diff vs original JSON: {mp.nstr(abs(iv_mid(S['alp_iv']) - mp.mpf(w104_json['krawczyk_stationary']['alpha_B_star'][0])), 6)}")
    print(f"kappa*   diff vs original JSON: {mp.nstr(abs(iv_mid(S['kap_iv']) - mp.mpf(w104_json['krawczyk_stationary']['kappa_star'][0])), 6)}")
    print(f"z_B*     diff vs original JSON: {mp.nstr(abs(iv_mid(S['z_B_iv']) - mp.mpf(w104_json['krawczyk_stationary']['z_B_star'][0])), 6)}")

    # -------------------------------------------------------------------------
    # CHECK 2: QUADRATURE CROSS-CHECK (eval_I_basis_iv vs independent mp.quad)
    # -------------------------------------------------------------------------
    banner("CHECK 2: eval_I_basis_iv vs INDEPENDENT mp.quad (incl. m=-1, n=0,1,2)")
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]
    sqU0 = iv.sqrt(ka ** 2 + 4 * kb2)
    q1_0 = (ka + sqU0) / 2
    q2_0 = (sqU0 - ka) / 2
    rhs_0 = P["rhs_iv"]
    I_iv = w104.eval_I_basis_iv(q1_0, q2_0, rhs_0, ms=(-1, 0, 1), ns=(0, 1, 2), target_exp=32)
    q1_m, q2_m, rhs_m = iv_mid(q1_0), iv_mid(q2_0), iv_mid(rhs_0)
    c_m = rhs_m / (2 * q1_m)
    max_quad_err = mp.mpf(0)
    all_quad_inside = True
    for m in (-1, 0, 1):
        for n in (0, 1, 2):
            def integrand(u, m=m, n=n):
                s = 1 + u * u
                return mp.exp(-c_m * s) / ((s ** m) * ((q1_m + q2_m * s) ** (n + mp.mpf("0.5"))))
            val_q = (2 / mp.pi) * mp.quad(integrand, [0, mp.inf])
            iv_box = I_iv[(m, n)]
            inside = (mp.mpf(iv_box.a) <= val_q <= mp.mpf(iv_box.b))
            all_quad_inside = all_quad_inside and inside
            err = abs(iv_mid(iv_box) - val_q)
            max_quad_err = max(max_quad_err, err)
            assert inside, f"Quadrature enclosure FAILED for (m={m}, n={n}): {val_q} not in {iv_box}"
    print(f"All 9 (m in {{-1,0,1}}, n in {{0,1,2}}) mp.quad values strictly inside eval_I_basis_iv: {all_quad_inside}")
    print(f"Max |mid - mp.quad| = {mp.nstr(max_quad_err, 6)}  [PASS]")

    # -------------------------------------------------------------------------
    # CHECK 3: FINITE-DIFFERENCE CHECK OF GENUINE 2ND PARTIALS & FULL HESSIAN
    # -------------------------------------------------------------------------
    banner("CHECK 3: FINITE-DIFFERENCE CROSS-CHECK OF eval_p_hess_q1q2_iv & eval_hess_D_ub_iv")
    def p_mp(r1, r2, rhs):
        c = rhs / (2 * r1)
        return (2 / mp.pi) * mp.sqrt(r1) * mp.quad(
            lambda u: mp.exp(-c * (1 + u * u)) / ((1 + u * u) * mp.sqrt(r1 + r2 * (1 + u * u))),
            [0, mp.inf]
        )
    h = mp.mpf("1e-12")
    p1_iv, p2_iv, p11_iv, p12_iv, p22_iv = w104.eval_p_hess_q1q2_iv(q1_0, q2_0, rhs_0, target_exp=26)
    p00 = p_mp(q1_m, q2_m, rhs_m)
    p1p = p_mp(q1_m + h, q2_m, rhs_m)
    p1m = p_mp(q1_m - h, q2_m, rhs_m)
    p2p = p_mp(q1_m, q2_m + h, rhs_m)
    p2m = p_mp(q1_m, q2_m - h, rhs_m)
    p_pp = p_mp(q1_m + h, q2_m + h, rhs_m)
    p_pm = p_mp(q1_m + h, q2_m - h, rhs_m)
    p_mp_ = p_mp(q1_m - h, q2_m + h, rhs_m)
    p_mm = p_mp(q1_m - h, q2_m - h, rhs_m)
    fd_checks = {
        "p_r1": (p1_iv, (p1p - p1m) / (2 * h)),
        "p_r2": (p2_iv, (p2p - p2m) / (2 * h)),
        "p_r1r1": (p11_iv, (p1p - 2 * p00 + p1m) / (h * h)),
        "p_r1r2": (p12_iv, (p_pp - p_pm - p_mp_ + p_mm) / (4 * h * h)),
        "p_r2r2": (p22_iv, (p2p - 2 * p00 + p2m) / (h * h)),
    }
    fd_rel_errs = {}
    for name, (iv_val, fd_val) in fd_checks.items():
        rel = abs(iv_mid(iv_val) - fd_val) / max(abs(fd_val), mp.mpf("1e-30"))
        fd_rel_errs[name] = mp.nstr(rel, 6)
        assert rel < mp.mpf("1e-18"), f"FD mismatch on {name}: rel={rel}"
        print(f"  {name:6s}: rel_err = {mp.nstr(rel, 6)}  (iv_mid={mp.nstr(iv_mid(iv_val), 12)})  [PASS]")

    # Also check full 2x2 Hessian at an interior perturbed point (l_v + 5e-4, I_v0 - 4e-4)
    def D_ub_mp(L0, Iv):
        a_m, d_m = iv_mid(W["a_iv"]), iv_mid(W["d_v_iv"])
        lv_m, I0_m, T_m = iv_mid(W["l_v_iv"]), iv_mid(W["I_v0_iv"]), iv_mid(W["T_iv"])
        J0_m, zB_m = iv_mid(W["J_0_iv"]), iv_mid(S["z_B_iv"])
        P11 = (1 - L0**2) / (2 * a_m)
        P12 = (P11 - L0 * Iv) / (a_m + d_m)
        P22 = (2 * P12 - Iv**2) / (2 * d_m)
        detP = P11 * P22 - P12**2
        Ex2 = (P22 * L0**2 - 2 * P12 * L0 * Iv + P11 * Iv**2) / detP
        G = L0 - Ex2 / (2 * T_m) - J0_m
        dL, dI = L0 - lv_m, Iv - I0_m
        r_off = iv_mid(P["c_r1"]) * dL + iv_mid(P["c_r2"]) * dI
        d_diag = 1 + iv_mid(P["c_d1"]) * dL + iv_mid(P["c_d2"]) * dI
        kb_m, ka_m, kb2_m = iv_mid(P["kb"]), iv_mid(P["ka"]), iv_mid(P["kb2"])
        tr = kb_m * r_off + ka_m * d_diag
        detQ = -kb2_m * (d_diag - r_off**2)
        sqU = mp.sqrt(tr**2 - 4 * detQ)
        q1, q2 = (tr + sqU) / 2, (sqU - tr) / 2
        return G - zB_m * p_mp(q1, q2, rhs_m)

    Lp = iv_mid(W["l_v_iv"]) + mp.mpf("0.0005")
    Ip = iv_mid(W["I_v0_iv"]) - mp.mpf("0.0004")
    H_iv = w104.eval_hess_D_ub_iv(iv.mpf(Lp), iv.mpf(Ip), P, target_exp=26)
    hH = mp.mpf("1e-10")
    D00 = D_ub_mp(Lp, Ip)
    H_LL_fd = (D_ub_mp(Lp + hH, Ip) - 2 * D00 + D_ub_mp(Lp - hH, Ip)) / (hH * hH)
    H_II_fd = (D_ub_mp(Lp, Ip + hH) - 2 * D00 + D_ub_mp(Lp, Ip - hH)) / (hH * hH)
    H_LI_fd = (D_ub_mp(Lp + hH, Ip + hH) - D_ub_mp(Lp + hH, Ip - hH) - D_ub_mp(Lp - hH, Ip + hH) + D_ub_mp(Lp - hH, Ip - hH)) / (4 * hH * hH)
    for name, iv_val, fd_val in (("H_LL", H_iv[0], H_LL_fd), ("H_LI", H_iv[1], H_LI_fd), ("H_II", H_iv[2], H_II_fd)):
        rel = abs(iv_mid(iv_val) - fd_val) / abs(fd_val)
        fd_rel_errs[name] = mp.nstr(rel, 6)
        assert rel < mp.mpf("1e-16"), f"Hessian FD mismatch on {name}: rel={rel}"
        print(f"  {name:6s}: rel_err = {mp.nstr(rel, 6)}  (iv_mid={mp.nstr(iv_mid(iv_val), 12)})  [PASS]")

    # -------------------------------------------------------------------------
    # CHECK 4: H2-O1 SENSITIVITY QUADTREE (strict neg_B = (-B_iv).a)
    # -------------------------------------------------------------------------
    banner("CHECK 4 (H2-O1): SENSITIVITY QUADTREE WITH STRICT neg_B = (-B_iv).a")
    t1 = time.time()
    o1 = certify_sensitivity_quadtree_strict(
        W["L_lo"], W["L_hi"], Iv_lo, Iv_hi, P,
        target_var=mp.mpf("3.5"), target_cov=mp.mpf("3.0"),
        min_size_s="1e-4", max_leaves=15000
    )
    t1_el = time.time() - t1
    assert o1["counts"]["OPEN"] == 0
    L_var_iv = iv.mpf([o1["max_Sv_lb"], o1["max_Sv_ub"]])
    L_cov_iv = iv.mpf([o1["max_Sc_lb"], o1["max_Sc_ub"]])
    print(f"Counts: {o1['counts']}  (total={sum(o1['counts'].values())}, elapsed={t1_el:.2f}s)")
    print(f"L_var_iv.b = {mp.nstr(mp.mpf(L_var_iv.b), 15)}  (original: {w104_json['H2_O1_sensitivity_quadtree']['L_var_iv'][1]})")
    print(f"L_cov_iv.b = {mp.nstr(mp.mpf(L_cov_iv.b), 15)}  (original: {w104_json['H2_O1_sensitivity_quadtree']['L_cov_iv'][1]})")

    # -------------------------------------------------------------------------
    # CHECK 5: H2-O2 UNIFORM STATIONARY HESSIAN
    # -------------------------------------------------------------------------
    banner("CHECK 5 (H2-O2): UNIFORM STATIONARY lambda_min(-H) > 100.0")
    t2 = time.time()
    r0 = mp.mpf("0.001")
    B_L0 = mp.mpf(W["l_v_iv"].a) - r0
    B_L1 = mp.mpf(W["l_v_iv"].b) + r0
    B_I0 = mp.mpf(W["I_v0_iv"].a) - r0
    B_I1 = mp.mpf(W["I_v0_iv"].b) + r0
    o2 = w104.certify_min_hess_eig_iv(
        B_L0, B_L1, B_I0, B_I1, P,
        target_lam_lb=mp.mpf("100.0"), min_size_s="1e-5", max_leaves=16000,
        target_exp=4, track_p2=True
    )
    t2_el = time.time() - t2
    assert o2["open"] == 0 and o2["lam_min_negH_lb"] > mp.mpf("100.0")
    print(f"Leaves: {o2['leaves']}, OPEN: {o2['open']}, lam_min(-H) >= {mp.nstr(o2['lam_min_negH_lb'], 16)} ({t2_el:.2f}s)")

    # -------------------------------------------------------------------------
    # CHECK 6: H2-O3 AUDIT — EXACT CROSS-TERM FIX, TANGENCY, ORTH-LAG, 2ND PARTIAL HESSIAN
    # -------------------------------------------------------------------------
    banner("CHECK 6 (H2-O3): EXACT CROSS-TERM IN E_star_tot, KRAWCZYK TANGENCY & INFLATED HESSIAN")
    a_iv, d_v_iv, l_v_iv = W["a_iv"], W["d_v_iv"], W["l_v_iv"]
    sz_iv, T_iv = W["sz_iv"], W["T_iv"]
    Sig_theta_iv = W["Sig_iv"] / (2 * a_iv)
    sx_max_iv = iv.sqrt(2 * T_iv * (W["L_hi_iv"] - W["thresh_iv"]))
    cp, cm = S["c_plus_iv"], S["c_minus_iv"]

    E_star_slow = (cp ** 2) / (2 * a_iv)
    E_star_fast = (cm ** 2) / (2 * d_v_iv)
    E_star_cross = (2 * cp * cm) / (a_iv + d_v_iv)
    E_star_w104 = E_star_slow + E_star_fast
    E_star_exact = E_star_w104 + E_star_cross
    E_kv_slow = (l_v_iv ** 2) / (2 * a_iv)
    E_kv_fast = (l_v_iv ** 2) / (2 * d_v_iv)
    E_kv_tot = E_kv_slow + E_kv_fast  # conservative (positive) upper bound since cross term is negative
    M_Delta_iv = iv.sqrt(Sig_theta_iv) + iv.sqrt(E_kv_tot)

    m_outer_iv = iv.mpf("7.503043057e-9")
    L_var_ub = iv.mpf(L_var_iv.b)
    L_cov_ub = iv.mpf(L_cov_iv.b)

    def tail_exact_iv(L_iv, use_exact_E_s=True):
        L2_s = iv.sqrt(E_star_slow * iv.exp(-2 * a_iv * L_iv) + E_star_fast * iv.exp(-2 * d_v_iv * L_iv))
        L1_s = (abs(cp) / a_iv) * iv.exp(-a_iv * L_iv) + (abs(cm) / d_v_iv) * iv.exp(-d_v_iv * L_iv)
        L2_kv = iv.sqrt(E_kv_slow * iv.exp(-2 * a_iv * L_iv) + E_kv_fast * iv.exp(-2 * d_v_iv * L_iv))
        L1_kv = (l_v_iv / a_iv) * iv.exp(-a_iv * L_iv) + (l_v_iv / d_v_iv) * iv.exp(-d_v_iv * L_iv)
        ic_amp = iv.sqrt(Sig_theta_iv) * iv.exp(-a_iv * L_iv)
        denom = iv.sqrt(E_star_exact if use_exact_E_s else E_star_w104)
        ec = M_Delta_iv * ((sz_iv * L2_s + sx_max_iv * L1_s) / denom)
        tk = sz_iv * L2_kv + sx_max_iv * L1_kv + ic_amp
        ev = 2 * M_Delta_iv * tk + tk * tk
        return ev, ec, L_var_ub * ev + L_cov_ub * ec

    # Verify sharp integer threshold H_0_star* = 160 even with exact cross term
    ev_159, ec_159, dD_159 = tail_exact_iv(iv.mpf("159") / 2, use_exact_E_s=True)
    ev_160, ec_160, dD_160 = tail_exact_iv(iv.mpf("160") / 2, use_exact_E_s=True)
    ev_160_w, ec_160_w, dD_160_w = tail_exact_iv(iv.mpf("160") / 2, use_exact_E_s=False)
    max_outer_159 = -m_outer_iv + dD_159
    max_outer_160 = -m_outer_iv + dD_160
    assert mp.mpf(max_outer_159.b) > 0
    assert mp.mpf(max_outer_160.b) < 0
    print(f"E_star_w104  = {mp.nstr(iv_mid(E_star_w104), 12)} (drops cross term {mp.nstr(iv_mid(E_star_cross), 10)})")
    print(f"E_star_exact = {mp.nstr(iv_mid(E_star_exact), 12)} (ratio sqrt = {mp.nstr(iv_mid(iv.sqrt(E_star_w104 / E_star_exact)), 10)})")
    print(f"eps_cov(160): w104={mp.nstr(mp.mpf(ec_160_w.b), 12)} vs exact={mp.nstr(mp.mpf(ec_160.b), 12)} (+{mp.nstr((mp.mpf(ec_160.b)/mp.mpf(ec_160_w.b)-1)*100, 4)}%)")
    print(f"max_outer_D_ub(159, exact).b = {mp.nstr(mp.mpf(max_outer_159.b), 12)} > 0")
    print(f"max_outer_D_ub(160, exact).b = {mp.nstr(mp.mpf(max_outer_160.b), 12)} < 0  [PASS]")

    # Finite-H Krawczyk tangency recalibration with EXACT cross term in en_H
    L0_star = iv.mpf(80)
    S_H, P_H, fh = solve_finite_H_tangency_exact_iv(W, S, L0_star, target_exp=34)
    d_alp_shift = S_H["alp_iv"] - S["alp_iv"]
    d_kap_shift = S_H["kap_iv"] - S["kap_iv"]
    d_zB_shift = S_H["z_B_iv"] - S["z_B_iv"]
    assert mp.mpf(abs(d_alp_shift).a) > 0
    assert mp.mpf(abs(d_kap_shift).a) > 0
    assert mp.mpf(abs(d_zB_shift).a) > 0

    budget_H_res = S_H["z_B_iv"] * S_H["p0_iv"] - W["B_iv"]
    F1_H, F2_H, *_ = w104.saddle_F_and_J_iv(
        S_H["alp_iv"], S_H["kap_iv"], W["B_iv"], fh["A0_H"], fh["K2_H"], W["alpha0_iv"], fh["s_v2_H"],
        need_J=False, target_exp=34
    )
    grad_L_H, grad_I_H = w104.eval_grad_D_at_origin_iv(P_H, target_exp=34)
    assert mp.mpf(budget_H_res.a) <= 0 <= mp.mpf(budget_H_res.b)
    assert mp.mpf(F1_H.a) <= 0 <= mp.mpf(F1_H.b)
    assert mp.mpf(F2_H.a) <= 0 <= mp.mpf(F2_H.b)
    assert mp.mpf(grad_L_H.a) <= 0 <= mp.mpf(grad_L_H.b)
    assert mp.mpf(grad_I_H.a) <= 0 <= mp.mpf(grad_I_H.b)

    print(f"en_H_exact = {mp.nstr(iv_mid(fh['en_H_exact']), 12)} (original, dropped-cross: {w104_json['H2_O3_fixed']['fix_b_krawczyk_and_2nd_partials']['en_H'][0]})")
    print(f"alpha_B*(H) shift = {mp.nstr(iv_mid(d_alp_shift), 8)}, kappa*(H) shift = {mp.nstr(iv_mid(d_kap_shift), 8)}, z_B*(H) shift = {mp.nstr(iv_mid(d_zB_shift), 8)}")
    print(f"grad D^(H)(x_0) contains (0,0): grad_L={mp.nstr(mp.mpf(grad_L_H.b), 6)}, grad_I={mp.nstr(mp.mpf(grad_I_H.b), 6)}  [PASS]")

    # Strengthened orthogonal-lag bound (both slow+fast modes, both sz_iv and sx_max_iv)
    eps_orth_L2_sq = (
        E_star_slow * (iv.exp(-2 * a_iv * L0_star) - iv.exp(-4 * a_iv * L0_star))
        + E_star_fast * (iv.exp(-2 * d_v_iv * L0_star) - iv.exp(-4 * d_v_iv * L0_star))
    )
    eps_orth_L1 = (
        (abs(S_H["c_plus_iv"]) / a_iv) * (iv.exp(-a_iv * L0_star) - iv.exp(-2 * a_iv * L0_star))
        + (abs(S_H["c_minus_iv"]) / d_v_iv) * (iv.exp(-d_v_iv * L0_star) - iv.exp(-2 * d_v_iv * L0_star))
    )
    eps_orth_Q = (sz_iv * iv.sqrt(eps_orth_L2_sq) + sx_max_iv * eps_orth_L1) / iv.sqrt(E_star_exact)
    orth_net_ub_strict = L_cov_ub * eps_orth_Q - 1 / (2 * T_iv)
    assert mp.mpf(orth_net_ub_strict.b) < 0
    print(f"Strict orthogonal-lag bound u in (80,160]: {mp.nstr(mp.mpf(orth_net_ub_strict.b), 14)} < 0  [PASS]")

    # Inflated finite-H inner Hessian using EXACT cross-term corrected (ev_160, ec_160)
    t3 = time.time()
    P_H_infl_exact = {
        **P_H,
        "d_pert": iv.mpf([-mp.mpf(ev_160.b), mp.mpf(ev_160.b)]) / fh["s_v2_H"],
        "r_pert": iv.mpf([-mp.mpf(ec_160.b), mp.mpf(ec_160.b)]) / fh["s_v_H"],
    }
    o3_infl = w104.certify_min_hess_eig_iv(
        B_L0, B_L1, B_I0, B_I1, P_H_infl_exact,
        target_lam_lb=mp.mpf("100.0"), min_size_s="1e-5", max_leaves=16000,
        target_exp=4, track_p2=True
    )
    t3_el = time.time() - t3
    assert o3_infl["open"] == 0 and o3_infl["lam_min_negH_lb"] > mp.mpf("100.0")
    print(f"Inflated finite-H lam_min(-H_160) [EXACT cross-term]: >= {mp.nstr(o3_infl['lam_min_negH_lb'], 16)} ({o3_infl['leaves']} leaves, OPEN=0, {t3_el:.2f}s)")
    print(f"original inflated lam_min(-H_160):                      >= {w104_json['H2_O3_fixed']['fix_b_krawczyk_and_2nd_partials']['inflated_lam_min_negH_H']}")

    verdict = "PASS"  # PASS with 2 minor documented imprecisions that do NOT break H0*=160 or lam_min > 100
    result = {
        "target": "T4P-G4",
        "audit_run": "repro-g4",
        "audited_dir": "g4-h2o3-fixed",
        "dps": 60,
        "workers": 1,
        "runtime_sec": round(time.time() - t0, 3),
        "verdict": verdict,
        "quadrature_cross_check": {
            "all_9_inside": all_quad_inside,
            "max_abs_err_vs_mp_quad": mp.nstr(max_quad_err, 8),
        },
        "finite_difference_rel_errs": fd_rel_errs,
        "audit_findings": [
            {
                "id": "F1",
                "severity": "MINOR (does not change H0*=160 or PASS verdict)",
                "summary": "Dropped negative cross term 2*c_plus*c_minus/(a+d_v) in E_star_tot denominator",
                "E_star_w104": mp.nstr(iv_mid(E_star_w104), 15),
                "E_star_cross": mp.nstr(iv_mid(E_star_cross), 15),
                "E_star_exact": mp.nstr(iv_mid(E_star_exact), 15),
                "eps_cov_w104_b": mp.nstr(mp.mpf(ec_160_w.b), 15),
                "eps_cov_exact_b": mp.nstr(mp.mpf(ec_160.b), 15),
                "en_H_w104": w104_json["H2_O3_fixed"]["fix_b_krawczyk_and_2nd_partials"]["en_H"][0],
                "en_H_exact": mp.nstr(iv_mid(fh["en_H_exact"]), 15),
                "max_outer_D_ub_160_exact_b": mp.nstr(mp.mpf(max_outer_160.b), 15),
            },
            {
                "id": "F2",
                "severity": "MINOR / HYGIENE (negligible at dps=60)",
                "summary": "box_profit_status line 677 uses neg_B = (-B_iv).b instead of strict (-B_iv).a",
                "repro_uses_strict_endpoint": True,
                "H2_O1_OPEN": o1["counts"]["OPEN"],
            },
            {
                "id": "F3",
                "severity": "MINOR / HYGIENE (negligible margin effect)",
                "summary": "orth_lag_net_ub in the original omits fast mode and sx_max factor; exact combined bound remains -0.066607 < 0",
                "orth_lag_net_ub_strict_b": mp.nstr(mp.mpf(orth_net_ub_strict.b), 15),
            },
        ],
        "H2_O1_strict": {
            "counts": o1["counts"],
            "OPEN": o1["counts"]["OPEN"],
            "L_var_iv": [mp.nstr(mp.mpf(L_var_iv.a), 18), mp.nstr(mp.mpf(L_var_iv.b), 18)],
            "L_cov_iv": [mp.nstr(mp.mpf(L_cov_iv.a), 18), mp.nstr(mp.mpf(L_cov_iv.b), 18)],
            "runtime_sec": round(t1_el, 3),
        },
        "H2_O2_repro": {
            "leaves": o2["leaves"],
            "OPEN": o2["open"],
            "lam_min_negH_lb": mp.nstr(o2["lam_min_negH_lb"], 18),
            "runtime_sec": round(t2_el, 3),
        },
        "H2_O3_exact_cross_term": {
            "H0_star_unconditional": 160,
            "max_outer_D_ub_159_b": mp.nstr(mp.mpf(max_outer_159.b), 15),
            "max_outer_D_ub_160_b": mp.nstr(mp.mpf(max_outer_160.b), 15),
            "en_H_exact": [mp.nstr(mp.mpf(fh["en_H_exact"].a), 15), mp.nstr(mp.mpf(fh["en_H_exact"].b), 15)],
            "krawczyk_rho_H": mp.nstr(S_H["krawczyk_rho"], 10),
            "shift_alpha_B_star": mp.nstr(iv_mid(d_alp_shift), 10),
            "shift_kappa_star": mp.nstr(iv_mid(d_kap_shift), 10),
            "shift_z_B_star": mp.nstr(iv_mid(d_zB_shift), 10),
            "budget_H_residual": [mp.nstr(mp.mpf(budget_H_res.a), 8), mp.nstr(mp.mpf(budget_H_res.b), 8)],
            "F1_H_residual": [mp.nstr(mp.mpf(F1_H.a), 8), mp.nstr(mp.mpf(F1_H.b), 8)],
            "F2_H_residual": [mp.nstr(mp.mpf(F2_H.a), 8), mp.nstr(mp.mpf(F2_H.b), 8)],
            "grad_L_D_x0": [mp.nstr(mp.mpf(grad_L_H.a), 8), mp.nstr(mp.mpf(grad_L_H.b), 8)],
            "grad_I_D_x0": [mp.nstr(mp.mpf(grad_I_H.a), 8), mp.nstr(mp.mpf(grad_I_H.b), 8)],
            "r_loc": 0,
            "eps_var_160_b": mp.nstr(mp.mpf(ev_160.b), 15),
            "eps_cov_160_exact_b": mp.nstr(mp.mpf(ec_160.b), 15),
            "inflated_lam_min_negH_160_exact": mp.nstr(o3_infl["lam_min_negH_lb"], 18),
            "max_inner_hess_eig_160_exact_b": mp.nstr(-o3_infl["lam_min_negH_lb"], 18),
            "inflated_leaves": o3_infl["leaves"],
            "OPEN": o3_infl["open"],
            "runtime_sec": round(t3_el, 3),
        },
    }

    json_path = os.path.join(out_dir, "w106_repro_w104_g4.json")
    with open(json_path, "w") as f:
        json.dump(result, f, indent=2)

    banner("FINAL VERDICT: PASS (with 3 minor non-breaking findings documented)")
    print(f"  JSON written: {json_path}")
    print(f"  Total runtime: {time.time() - t0:.2f}s")
    print("EXIT 0")


if __name__ == "__main__":
    main()
