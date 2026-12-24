#!/usr/bin/env python3
"""
repro_g4_h159_h160.py: recompute the outer upper bound of the finite-horizon
test at H = 159 and H = 160 (v = 0.20) and check the sign split
    outer UB(159) = +1.0301e-9 > 0,     outer UB(160) = -1.5849e-10 < 0.

Standalone: needs only Python 3 and mpmath (the archive pins mpmath==1.4.1).
Nothing is read from the shipped record `verification/w106_repro_w104_g4.json`
to produce the numbers; it is opened only at the end for comparison.

Formula
-------
Calibration: a = 0.3, Sigma = sigma_z = 1, k = 0.05, f = 0.20, tau = 0.10,
v = 0.20. With L = H/2 (the deviation is truncated at lag L):

    outer UB(H) = -m_outer + L_var * eps_var(L) + L_cov * eps_cov(L)

 * m_outer > 0: certified margin of the STATIONARY objective on the outer
   region, sup D_ub <= -m_outer outside the box of radius 0.001 around
   (l_v, I_v0). This is the one input not recomputed here. Its default is the
   recorded constant 7.503043057e-9; `repro_g4_m_outer.py` regenerates it from
   the formulas (about 40 CPU-minutes) and its output can be passed with
   --m-outer.
 * L_var, L_cov: upper bounds of |z_B dp/dVar| and |z_B dp/dCov| over the
   profit-feasible region, from an adaptive quadtree (recomputed here).
 * Tails of the two-mode kernels c_+ e^{-a t} + c_- e^{-d_v t} (sanction) and
   l_v (e^{-a t}, e^{-d_v t}) (filter), with
     E*_slow = c_+^2/(2a), E*_fast = c_-^2/(2 d_v), E*_cross = 2 c_+ c_-/(a + d_v),
     E* = E*_slow + E*_fast + E*_cross            (exact kernel energy),
     L2_s  = sqrt(E*_slow e^{-2aL} + E*_fast e^{-2 d_v L}),
     L1_s  = |c_+|/a e^{-aL} + |c_-|/d_v e^{-d_v L},
     L2_kv = sqrt(l_v^2/(2a) e^{-2aL} + l_v^2/(2 d_v) e^{-2 d_v L}),
     L1_kv = l_v/a e^{-aL} + l_v/d_v e^{-d_v L},
     ic    = sqrt(Sigma/(2a)) e^{-aL},
     M     = sqrt(Sigma/(2a)) + sqrt(l_v^2/(2a) + l_v^2/(2 d_v)),
     sx    = sqrt(2 T (L_hi - (kT + f))),
     eps_cov = M (sigma_z L2_s + sx L1_s)/sqrt(E*),
     t_kv    = sigma_z L2_kv + sx L1_kv + ic,
     eps_var = 2 M t_kv + t_kv^2.
 * (c_+, c_-) come from the stationary saddle (alpha*, kappa*), enclosed by a
   2D Krawczyk step:  c_+ = a ell0/d_v,  c_- = -2 d_v (alpha*/(2 l_v) + ell0/(2 d_v)).

All arithmetic is outward-rounded mpmath.iv at 60 digits. The numerical
routines are copied verbatim from the original generators.

Usage
-----
  python3 -B repro_g4_h159_h160.py
  python3 -B repro_g4_h159_h160.py --m-outer 7.503043057e-9
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys
sys.dont_write_bytecode = True

import argparse
import json
import os
import time
import mpmath as mp

mp.mp.dps = 60
mp.iv.dps = 60
iv = mp.iv


# =============================================================================
# Witness at v = 0.20, quadrature, stationary saddle, sensitivities
# verbatim from verify_g4_h2o3_fixed.py
# =============================================================================

def iv_mid(x):
    return (mp.mpf(x.a) + mp.mpf(x.b)) / 2 if isinstance(x, iv.mpf) else mp.mpf(x)

def iv_width(x):
    return mp.mpf(x.b) - mp.mpf(x.a)

def certify_iv_root(fn_mp, fn_iv, seed_str, half_width_str="1e-45"):
    root = mp.findroot(fn_mp, mp.mpf(seed_str))
    for hw_str in (half_width_str, "1e-35", "1e-25"):
        hw = mp.mpf(hw_str)
        lo, hi = root - hw, root + hw
        flo, fhi = fn_iv(iv.mpf(lo)), fn_iv(iv.mpf(hi))
        if (flo.b < 0 and fhi.a > 0) or (flo.a > 0 and fhi.b < 0):
            return iv.mpf([lo, hi])
    raise AssertionError(f"IVT root bracket failed near {seed_str}")

def eval_I_basis_iv(r1, r2, rhs, ms=(0, 1, 2), ns=(0, 1, 2), a_strip_str="0.6", target_exp=36):
    """
    Rigorous outward-rounded mpmath.iv enclosure of:
      I_{m,n}(r1, r2, rhs) = (1/pi) int_{-infty}^{infty}
          exp(-c (1+u^2)) / ((1+u^2)^m (r1 + r2(1+u^2))^{n+1/2}) du
    where c = rhs / (2 r1) > 0, r1 > 0, r2 > 0.
    Exact Cauchy-strip aliasing bound + real-axis truncation tail bound for m >= -1.
    """
    assert r1.a > 0 and r2.a > 0 and rhs.a > 0
    assert all(m >= -1 for m in ms), "Tail/aliasing formula tailored for m >= -1"
    c = rhs / (2 * r1)
    c_lo = mp.mpf(c.a)
    r1_lo = mp.mpf(r1.a)
    r2_lo = mp.mpf(r2.a)

    a = mp.mpf(a_strip_str)
    assert 0 < a < 1
    oma2 = 1 - a * a
    log_target = (target_exp + 8) * mp.log(10)
    U = mp.ceil(mp.sqrt(log_target / c_lo) * 10) / 10
    if U < 2:
        U = mp.mpf(2)
    h_max = (2 * mp.pi * a) / (log_target + c_lo * a * a + 10)
    N = int(mp.ceil(U / h_max))
    h = iv.mpf(U) / N

    sums = {(m, n): iv.mpf(0) for m in ms for n in ns}
    for k in range(N + 1):
        u = k * h
        w = iv.mpf("0.5") if k == 0 else iv.mpf(1)
        s = 1 + u * u
        D = r1 + r2 * s
        e = iv.exp(-c * s)
        we = w * e
        sqD = iv.sqrt(D)
        inv_s = 1 / s if any(m > 0 for m in ms) else None
        s_pows = {}
        for m in ms:
            if m == 0:
                s_pows[m] = iv.mpf(1)
            elif m == 1:
                s_pows[m] = inv_s
            elif m == 2:
                s_pows[m] = inv_s * inv_s
            elif m == -1:
                s_pows[m] = s
            else:
                s_pows[m] = s ** (-m)
        inv_sqD = 1 / sqD
        inv_D = (1 / D) if any(n > 0 for n in ns) else None
        D_pows = {}
        for n in ns:
            if n == 0:
                D_pows[n] = inv_sqD
            elif n == 1:
                D_pows[n] = inv_sqD * inv_D
            elif n == 2:
                D_pows[n] = inv_sqD * inv_D * inv_D
            else:
                D_pows[n] = inv_sqD / (D ** n)
        for m in ms:
            wes = we * s_pows[m]
            for n in ns:
                sums[(m, n)] += wes * D_pows[n]

    two_h_pi = (2 * h) / iv.pi
    inv_sqrt_pi_c = 1 / mp.sqrt(mp.pi * c_lo)
    denom_exp = mp.exp(2 * mp.pi * a / mp.mpf(h.b)) - 1
    e_cU2 = mp.exp(-c_lo * (1 + U * U))
    e_ca2 = mp.exp(-c_lo * oma2)
    D_strip_lo = r1_lo + r2_lo * oma2
    D_tail_lo = r1_lo + r2_lo * (1 + U * U)

    res = {}
    for m in ms:
        for n in ns:
            if m >= 0:
                M_a = (e_ca2 / ((oma2 ** m) * (D_strip_lo ** (n + mp.mpf("0.5"))))) * inv_sqrt_pi_c
            else:
                M_a = (e_ca2 / (D_strip_lo ** (n + mp.mpf("0.5")))) * (1 + a * a + 1 / (2 * c_lo)) * inv_sqrt_pi_c
            alias_err = (2 * M_a) / denom_exp

            if m >= 0:
                tail_err = (2 / mp.pi) * (e_cU2 / (((1 + U * U) ** m) * (D_tail_lo ** (n + mp.mpf("0.5"))))) / (2 * c_lo * U)
            else:
                tail_err = (2 / mp.pi) * (e_cU2 / (D_tail_lo ** (n + mp.mpf("0.5")))) * (
                    (1 + U * U) / (2 * c_lo * U) + 1 / (4 * c_lo * c_lo * U)
                )

            tot_err = alias_err + tail_err
            res[(m, n)] = two_h_pi * sums[(m, n)] + iv.mpf([-tot_err, tot_err])
    return res

def eval_p_es_monotone_iv(r1, r2, rhs, target_exp=36):
    I_lo = eval_I_basis_iv(iv.mpf(r1.a), iv.mpf(r2.b), iv.mpf(rhs.b), ms=(1, 2), ns=(0,), target_exp=target_exp)
    I_hi = eval_I_basis_iv(iv.mpf(r1.b), iv.mpf(r2.a), iv.mpf(rhs.a), ms=(1, 2), ns=(0,), target_exp=target_exp)
    sr1_a = iv.sqrt(iv.mpf(r1.a))
    sr1_b = iv.sqrt(iv.mpf(r1.b))
    p_lo = sr1_a * I_lo[(1, 0)]
    p_hi = sr1_b * I_hi[(1, 0)]
    es_lo = (iv.mpf(r1.a) * sr1_a) * I_lo[(2, 0)]
    es_hi = (iv.mpf(r1.b) * sr1_b) * I_hi[(2, 0)]
    return iv.mpf([p_lo.a, p_hi.b]), iv.mpf([es_lo.a, es_hi.b])

def eval_p_es_derivs_iv(r1, r2, rhs, need_hess=True, target_exp=36):
    ms = (-1, 0, 1, 2) if need_hess else (0, 1, 2)
    ns = (0, 1, 2) if need_hess else (0, 1)
    I = eval_I_basis_iv(r1, r2, rhs, ms=ms, ns=ns, target_exp=target_exp)
    c = rhs / (2 * r1)
    sr1 = iv.sqrt(r1)
    ir1 = 1 / sr1
    r1_32 = r1 * sr1

    p = sr1 * I[(1, 0)]
    es = r1_32 * I[(2, 0)]

    p_r1 = (sr1 / (2 * r1)) * I[(1, 0)] + c * ir1 * I[(0, 0)] - (sr1 / 2) * I[(1, 1)]
    p_r2 = -(sr1 / 2) * I[(0, 1)]
    p_rhs = -(ir1 / 2) * I[(0, 0)]

    es_r1 = (iv.mpf("1.5") * sr1) * I[(2, 0)] + c * sr1 * I[(1, 0)] - (r1_32 / 2) * I[(2, 1)]
    es_r2 = -(r1_32 / 2) * I[(1, 1)]
    es_rhs = -p / 2

    out = {
        "p": p, "es": es,
        "p_r1": p_r1, "p_r2": p_r2, "p_rhs": p_rhs,
        "es_r1": es_r1, "es_r2": es_r2, "es_rhs": es_rhs,
    }
    if need_hess:
        dI20_r1 = (c / r1) * I[(1, 0)] - iv.mpf("0.5") * I[(2, 1)]
        dI10_r1 = (c / r1) * I[(0, 0)] - iv.mpf("0.5") * I[(1, 1)]
        dI21_r1 = (c / r1) * I[(1, 1)] - iv.mpf("1.5") * I[(2, 2)]

        es_r1r1 = (
            iv.mpf("0.75") * ir1 * I[(2, 0)]
            + iv.mpf("1.5") * sr1 * dI20_r1
            - iv.mpf("0.5") * c * ir1 * I[(1, 0)]
            + c * sr1 * dI10_r1
            - iv.mpf("0.75") * sr1 * I[(2, 1)]
            - iv.mpf("0.5") * r1_32 * dI21_r1
        )
        es_r1r2 = (
            -iv.mpf("0.75") * sr1 * I[(1, 1)]
            - iv.mpf("0.5") * c * sr1 * I[(0, 1)]
            + iv.mpf("0.75") * r1_32 * I[(1, 2)]
        )
        es_r2r2 = iv.mpf("0.75") * r1_32 * I[(0, 2)]
        out.update({
            "es_r1r1": es_r1r1, "es_r1r2": es_r1r2, "es_r2r2": es_r2r2,
            "es_r1rhs": -p_r1 / 2, "es_r2rhs": -p_r2 / 2, "es_rhsrhs": -p_rhs / 2,
        })
    return out

def eval_p_grad_q1q2_iv(r1, r2, rhs, target_exp=14):
    I = eval_I_basis_iv(r1, r2, rhs, ms=(0, 1), ns=(0, 1), target_exp=target_exp)
    c = rhs / (2 * r1)
    sr1 = iv.sqrt(r1)
    ir1 = 1 / sr1
    p_r1 = (ir1 / 2) * I[(1, 0)] + c * ir1 * I[(0, 0)] - (sr1 / 2) * I[(1, 1)]
    p_r2 = -(sr1 / 2) * I[(0, 1)]
    return p_r1, p_r2

def setup_witness5():
    a_iv, Sig_iv, sz_iv = iv.mpf("0.3"), iv.mpf("1.0"), iv.mpf("1.0")
    k_iv, f_iv, tau_iv = iv.mpf("0.05"), iv.mpf("0.20"), iv.mpf("0.10")
    v_iv = iv.mpf("0.20")
    a_mp, Sig_mp, k_mp, f_mp = mp.mpf("0.3"), mp.mpf("1.0"), mp.mpf("0.05"), mp.mpf("0.20")

    def l_mp(u): return mp.sqrt(Sig_mp - 2 * a_mp * u)
    def l_iv(u): return iv.sqrt(Sig_iv - 2 * a_iv * u)

    v0_iv = certify_iv_root(
        lambda u: l_mp(u) * (1 - mp.sqrt(2 * k_mp / u)) - f_mp,
        lambda u: l_iv(u) * (1 - iv.sqrt(2 * k_iv / u)) - f_iv,
        "0.16"
    )
    T_iv = l_iv(v0_iv) / iv.sqrt(2 * k_iv * v0_iv)
    thresh_iv = k_iv * T_iv + f_iv

    a_m, T_m, th_m = iv_mid(a_iv), iv_mid(T_iv), iv_mid(thresh_iv)
    def g1d_mp(L0): return L0 - a_m * L0**2 / (T_m * (1 - L0**2)) - th_m
    def g1d_iv(L0): return L0 - a_iv * L0**2 / (T_iv * (1 - L0**2)) - thresh_iv

    L_lo_seed, L_hi_seed = None, None
    prev_x = mp.mpf("0.01")
    prev_f = g1d_mp(prev_x)
    for j in range(1, 100):
        x = mp.mpf("0.01") + (mp.mpf("0.999") - mp.mpf("0.01")) * j / 100
        fx = g1d_mp(x)
        if prev_f < 0 and fx > 0 and L_lo_seed is None:
            L_lo_seed = mp.nstr((prev_x + x) / 2, 12)
        if prev_f > 0 and fx < 0:
            L_hi_seed = mp.nstr((prev_x + x) / 2, 12)
        prev_x, prev_f = x, fx
    L_lo_iv = certify_iv_root(g1d_mp, g1d_iv, L_lo_seed, "1e-40")
    L_hi_iv = certify_iv_root(g1d_mp, g1d_iv, L_hi_seed, "1e-40")
    assert g1d_iv(iv.mpf(L_lo_iv.a)).b < 0
    assert g1d_iv(iv.mpf(L_hi_iv.b)).b < 0

    l_v_iv = l_iv(v_iv)
    b_v_iv = l_v_iv / (v_iv * sz_iv)
    d_v_iv = a_iv + b_v_iv * l_v_iv / sz_iv
    I_v0_iv = l_v_iv / (2 * d_v_iv)
    J_0_iv = l_v_iv * sz_iv - l_v_iv**2 / (2 * T_iv * v_iv)
    B_iv = J_0_iv - k_iv * T_iv - f_iv
    s_v2_iv = tau_iv**2 + v_iv - l_v_iv**2 / (2 * d_v_iv)
    s_v_iv = iv.sqrt(s_v2_iv)
    c_g_iv = (a_iv - l_v_iv / (2 * T_iv * v_iv**2)) / d_v_iv
    ell0_iv = 1 / c_g_iv
    A0_iv = (a_iv / (2 * d_v_iv**2)) * ell0_iv**2
    K2_iv = d_v_iv / (2 * l_v_iv**2)
    alpha0_iv = -l_v_iv * ell0_iv / d_v_iv

    return {
        "a_iv": a_iv, "Sig_iv": Sig_iv, "sz_iv": sz_iv,
        "k_iv": k_iv, "f_iv": f_iv, "tau_iv": tau_iv, "v_iv": v_iv,
        "v0_iv": v0_iv, "T_iv": T_iv, "thresh_iv": thresh_iv,
        "L_lo": mp.mpf(L_lo_iv.a), "L_hi": mp.mpf(L_hi_iv.b),
        "L_hi_iv": L_hi_iv,
        "l_v_iv": l_v_iv, "b_v_iv": b_v_iv, "d_v_iv": d_v_iv,
        "I_v0_iv": I_v0_iv, "J_0_iv": J_0_iv, "B_iv": B_iv,
        "s_v2_iv": s_v2_iv, "s_v_iv": s_v_iv,
        "c_g_iv": c_g_iv, "ell0_iv": ell0_iv,
        "A0_iv": A0_iv, "K2_iv": K2_iv, "alpha0_iv": alpha0_iv,
    }

def spectral_from_alp_iv(alp, A0, K2, alpha0, s_v2):
    da = alp - alpha0
    bet2 = A0 + K2 * da * da
    bet = iv.sqrt(bet2)
    U = alp * alp + 4 * s_v2 * bet2
    sqU = iv.sqrt(U)
    U_a = 2 * alp + 8 * s_v2 * K2 * da
    U_aa = 2 + 8 * s_v2 * K2
    sqU_a = U_a / (2 * sqU)
    sqU_aa = (2 * U_aa * U - U_a * U_a) / (4 * U * sqU)
    inv_2sv2 = 1 / (2 * s_v2)
    r1 = (alp + sqU) * inv_2sv2
    r2 = (sqU - alp) * inv_2sv2
    r1_a = (1 + sqU_a) * inv_2sv2
    r2_a = (sqU_a - 1) * inv_2sv2
    r1_aa = sqU_aa * inv_2sv2
    r2_aa = sqU_aa * inv_2sv2
    return bet, r1, r2, r1_a, r2_a, r1_aa, r2_aa

def saddle_F_and_J_iv(alp, kap, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True, target_exp=34):
    bet, r1, r2, r1_a, r2_a, r1_aa, r2_aa = spectral_from_alp_iv(alp, A0_iv, K2_iv, alpha0_iv, s_v2_iv)
    rhs = 2 * kap + alp / s_v2_iv
    rhs_a = 1 / s_v2_iv
    rhs_k = iv.mpf(2)
    d = eval_p_es_derivs_iv(r1, r2, rhs, need_hess=need_J, target_exp=target_exp)
    p, es = d["p"], d["es"]
    p_a = d["p_r1"] * r1_a + d["p_r2"] * r2_a + d["p_rhs"] * rhs_a
    p_k = d["p_rhs"] * rhs_k
    es_a = d["es_r1"] * r1_a + d["es_r2"] * r2_a + d["es_rhs"] * rhs_a

    F1 = (1 - kap * B_iv) * p - B_iv * es
    F2 = es_a
    if not need_J:
        return F1, F2, d, bet, r1, r2, rhs

    F1_a = (1 - kap * B_iv) * p_a - B_iv * es_a
    F1_k = (1 - kap * B_iv) * p_k
    es_aa = (
        d["es_r1"] * r1_aa + d["es_r2"] * r2_aa
        + d["es_r1r1"] * r1_a * r1_a
        + 2 * d["es_r1r2"] * r1_a * r2_a
        + d["es_r2r2"] * r2_a * r2_a
        + 2 * d["es_r1rhs"] * r1_a * rhs_a
        + 2 * d["es_r2rhs"] * r2_a * rhs_a
        + d["es_rhsrhs"] * rhs_a * rhs_a
    )
    es_ak = -p_a
    return (F1, F2), ((F1_a, F1_k), (es_aa, es_ak)), d, bet, r1, r2, rhs

def certify_saddle_krawczyk(B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, alp_seed, kap_seed,
                            a_iv, d_v_iv, l_v_iv, ell0_iv, target_exp=34, norm_scale=None):
    if norm_scale is None:
        norm_scale = iv.mpf(1)
    a_m, k_m = mp.mpf(alp_seed), mp.mpf(kap_seed)
    for _ in range(8):
        (f1, f2), ((j11, j12), (j21, j22)), *_ = saddle_F_and_J_iv(
            iv.mpf(a_m), iv.mpf(k_m), B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv,
            need_J=True, target_exp=target_exp
        )
        fv1, fv2 = iv_mid(f1), iv_mid(f2)
        m11, m12, m21, m22 = iv_mid(j11), iv_mid(j12), iv_mid(j21), iv_mid(j22)
        det = m11 * m22 - m12 * m21
        da = -(m22 * fv1 - m12 * fv2) / det
        dk = -(-m21 * fv1 + m11 * fv2) / det
        a_m += da
        k_m += dk
        if max(abs(da), abs(dk)) < mp.mpf("1e-35"):
            break

    ma, mk = iv.mpf(a_m), iv.mpf(k_m)
    (Fm1, Fm2), ((Jm11, Jm12), (Jm21, Jm22)), *_ = saddle_F_and_J_iv(
        ma, mk, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True, target_exp=target_exp
    )
    m11, m12, m21, m22 = iv_mid(Jm11), iv_mid(Jm12), iv_mid(Jm21), iv_mid(Jm22)
    det = m11 * m22 - m12 * m21
    Y11, Y12 = iv.mpf(m22 / det), iv.mpf(-m12 / det)
    Y21, Y22 = iv.mpf(-m21 / det), iv.mpf(m11 / det)

    YF1 = Y11 * Fm1 + Y12 * Fm2
    YF2 = Y21 * Fm1 + Y22 * Fm2
    hw_a = max(abs(mp.mpf(YF1.a)), abs(mp.mpf(YF1.b))) * mp.mpf("3.0") + mp.mpf("1e-40")
    hw_k = max(abs(mp.mpf(YF2.a)), abs(mp.mpf(YF2.b))) * mp.mpf("3.0") + mp.mpf("1e-40")
    A = iv.mpf([a_m - hw_a, a_m + hw_a])
    K = iv.mpf([k_m - hw_k, k_m + hw_k])

    rho_inf = mp.mpf("inf")
    certified = False
    for _it in range(1, 6):
        _, ((J11, J12), (J21, J22)), *_ = saddle_F_and_J_iv(
            A, K, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True, target_exp=target_exp
        )
        M11 = 1 - (Y11 * J11 + Y12 * J21)
        M12 = -(Y11 * J12 + Y12 * J22)
        M21 = -(Y21 * J11 + Y22 * J21)
        M22 = 1 - (Y21 * J12 + Y22 * J22)
        rho_inf = max(mp.mpf(abs(M11).b) + mp.mpf(abs(M12).b),
                      mp.mpf(abs(M21).b) + mp.mpf(abs(M22).b))
        dA, dK = A - ma, K - mk
        KA = ma - YF1 + (M11 * dA + M12 * dK)
        KK = mk - YF2 + (M21 * dA + M22 * dK)
        inside = (mp.mpf(KA.a) > mp.mpf(A.a) and mp.mpf(KA.b) < mp.mpf(A.b)
                  and mp.mpf(KK.a) > mp.mpf(K.a) and mp.mpf(KK.b) < mp.mpf(K.b)
                  and rho_inf < 1)
        if not inside:
            if certified:
                break
            raise AssertionError(f"Krawczyk contraction failed: rho={rho_inf}, KA={KA}, A={A}")
        certified = True
        new_A = iv.mpf([max(mp.mpf(A.a), mp.mpf(KA.a)), min(mp.mpf(A.b), mp.mpf(KA.b))])
        new_K = iv.mpf([max(mp.mpf(K.a), mp.mpf(KK.a)), min(mp.mpf(K.b), mp.mpf(KK.b))])
        if iv_width(new_A) >= iv_width(A) * mp.mpf("0.98") and iv_width(new_K) >= iv_width(K) * mp.mpf("0.98"):
            A, K = new_A, new_K
            break
        A, K = new_A, new_K

    assert certified
    bet_iv, r1_iv, r2_iv, *_ = spectral_from_alp_iv(A, A0_iv, K2_iv, alpha0_iv, s_v2_iv)
    rhs_iv = 2 * K + A / s_v2_iv
    p0_iv, es0_iv = eval_p_es_monotone_iv(r1_iv, r2_iv, rhs_iv, target_exp=target_exp)
    z_B_iv = B_iv / p0_iv
    c_plus_iv = norm_scale * (a_iv * ell0_iv / d_v_iv)
    c_minus_iv = norm_scale * (-2 * d_v_iv * (A / (2 * l_v_iv) + ell0_iv / (2 * d_v_iv)))
    return {
        "alp_iv": A, "kap_iv": K, "bet_iv": bet_iv,
        "rhs_iv": rhs_iv, "p0_iv": p0_iv, "es0_iv": es0_iv, "z_B_iv": z_B_iv,
        "c_plus_iv": c_plus_iv, "c_minus_iv": c_minus_iv,
        "krawczyk_rho": rho_inf,
    }

def make_spectral_params(W, S, extra_var_pert=None, extra_cov_pert=None):
    a_iv, d_v_iv, l_v_iv, I_v0_iv = W["a_iv"], W["d_v_iv"], W["l_v_iv"], W["I_v0_iv"]
    s_v2_iv, s_v_iv = W["s_v2_iv"], W["s_v_iv"]
    alp_iv, bet_iv, cp_iv, cm_iv = S["alp_iv"], S["bet_iv"], S["c_plus_iv"], S["c_minus_iv"]
    return {
        "a_iv": a_iv, "d_v_iv": d_v_iv, "l_v_iv": l_v_iv, "I_v0_iv": I_v0_iv,
        "J_0_iv": W["J_0_iv"], "B_iv": W["B_iv"], "T_iv": W["T_iv"],
        "s_v2_iv": s_v2_iv, "s_v_iv": s_v_iv,
        "rhs_iv": S["rhs_iv"], "p0_iv": S["p0_iv"], "z_B_iv": S["z_B_iv"],
        "c_r1": cp_iv / (2 * a_iv * bet_iv * s_v_iv),
        "c_r2": cm_iv / (bet_iv * s_v_iv),
        "c_d1": -l_v_iv / (a_iv * s_v2_iv),
        "c_d2": -2 * l_v_iv / s_v2_iv,
        "kb": 2 * bet_iv / s_v_iv,
        "ka": alp_iv / s_v2_iv,
        "kb2": (bet_iv / s_v_iv) ** 2,
        "d_pert": (extra_var_pert / s_v2_iv) if extra_var_pert is not None else iv.mpf(0),
        "r_pert": (extra_cov_pert / s_v_iv) if extra_cov_pert is not None else iv.mpf(0),
    }

def eval_sens_box_iv(Lb, Ib, P, target_exp=14):
    dL_b = Lb - P["l_v_iv"]
    dI_b = Ib - P["I_v0_iv"]
    r_off = P["c_r1"] * dL_b + P["c_r2"] * dI_b
    d_diag = 1 + P["c_d1"] * dL_b + P["c_d2"] * dI_b
    ds = d_diag - r_off * r_off
    if not (d_diag.a > 0 and ds.a > 0):
        return None
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]
    tr = kb * r_off + ka * d_diag
    detQ = -kb2 * ds
    U = tr * tr - 4 * detQ
    if not (U.a > 0):
        return None
    sqU = iv.sqrt(U)
    q1 = (tr + sqU) / 2
    q2 = (sqU - tr) / 2
    if not (q1.a > 0 and q2.a > 0):
        return None

    U_d = 2 * tr * ka + 4 * kb2
    U_r = 2 * tr * kb - 8 * kb2 * r_off
    sqU_d = U_d / (2 * sqU)
    sqU_r = U_r / (2 * sqU)
    q1_d, q2_d = (ka + sqU_d) / 2, (sqU_d - ka) / 2
    q1_r, q2_r = (kb + sqU_r) / 2, (sqU_r - kb) / 2

    p1, p2 = eval_p_grad_q1q2_iv(q1, q2, P["rhs_iv"], target_exp=target_exp)
    dp_dVar = (p1 * q1_d + p2 * q2_d) / P["s_v2_iv"]
    dp_dCov = (p1 * q1_r + p2 * q2_r) / P["s_v_iv"]
    return abs(P["z_B_iv"] * dp_dVar), abs(P["z_B_iv"] * dp_dCov)

def enclose_Iv_bounds_iv(L_lo_mp, L_hi_mp, a_iv, d_v_iv, M=256):
    ad_iv = a_iv + d_v_iv
    Iv_lo_out = mp.mpf("inf")
    Iv_hi_out = mp.mpf("-inf")
    min_det_removable = mp.mpf("inf")
    for j in range(M):
        l0 = L_lo_mp + (L_hi_mp - L_lo_mp) * j / M
        l1 = L_lo_mp + (L_hi_mp - L_lo_mp) * (j + 1) / M
        Lb = iv.mpf([l0, l1])
        P11 = (1 - Lb * Lb) / (2 * a_iv)
        c2 = -P11 / (2 * d_v_iv) - (Lb * Lb) / (ad_iv * ad_iv)
        c1 = -(Lb * P11) / (d_v_iv * ad_iv) + (2 * Lb * P11) / (ad_iv * ad_iv)
        c0 = (P11 * P11) / (d_v_iv * ad_iv) - (P11 * P11) / (ad_iv * ad_iv)
        assert c2.b < 0
        disc = c1 * c1 - 4 * c2 * c0
        assert disc.a > 0
        sq_disc = iv.sqrt(disc)
        r_minus = (-c1 + sq_disc) / (2 * c2)
        r_plus = (-c1 - sq_disc) / (2 * c2)
        Iv_lo_out = min(Iv_lo_out, mp.mpf(r_minus.a))
        Iv_hi_out = max(Iv_hi_out, mp.mpf(r_plus.b))

        Iv_rem = (Lb * P11) / (ad_iv + Lb * Lb)
        P12_rem = (P11 - Lb * Iv_rem) / ad_iv
        P22_rem = (2 * P12_rem - Iv_rem * Iv_rem) / (2 * d_v_iv)
        det_rem = P11 * P22_rem - P12_rem * P12_rem
        min_det_removable = min(min_det_removable, mp.mpf(det_rem.a))
    assert min_det_removable > 0
    return Iv_lo_out, Iv_hi_out, min_det_removable

# =============================================================================
# Sensitivity quadtree with strict profit endpoint
# verbatim from repro_w104_g4.py
# =============================================================================

def box_profit_status_strict(l0, l1, i0, i1, P):
    """Exact copy of box_profit_status with strict neg_B = (-B_iv).a."""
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

        s_res = eval_sens_box_iv(Lb, Ib, P, target_exp=12)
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


# =============================================================================
# DRIVER: H = 159 / H = 160 outer upper bound
# =============================================================================

DEFAULT_RECORD = "verification/w106_repro_w104_g4.json"
M_OUTER_RECORDED = "7.503043057e-9"
# Constants printed in Certificate 6.24 of the monograph (for comparison only).
PRINTED = {
    "alpha_B_star": "0.1210231057633431742339",
    "kappa_star": "11.01649093226979901706",
    "z_B_star": "7.643619099702771732195",
}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--m-outer", default=M_OUTER_RECORDED,
                    help="certified stationary outer margin m_outer > 0 (input)")
    ap.add_argument("--record", default=DEFAULT_RECORD)
    ap.add_argument("--h-scan", default="150,170", help="integer horizon range scanned for the sign change")
    ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                  "g4_h159_h160_result.json"))
    args = ap.parse_args()
    t0 = time.time()
    print(f"mpmath {mp.__version__}; mpmath.iv at {mp.iv.dps} digits")

    # 1. Witness and stationary saddle (Krawczyk). The seeds are Newton starting points only.
    W = setup_witness5()
    S = certify_saddle_krawczyk(
        W["B_iv"], W["A0_iv"], W["K2_iv"], W["alpha0_iv"], W["s_v2_iv"],
        alp_seed="0.1210231", kap_seed="11.01649",
        a_iv=W["a_iv"], d_v_iv=W["d_v_iv"], l_v_iv=W["l_v_iv"], ell0_iv=W["ell0_iv"],
        target_exp=34,
    )
    assert S["krawczyk_rho"] < 1
    P = make_spectral_params(W, S)
    Iv_lo, Iv_hi, min_det_rem = enclose_Iv_bounds_iv(W["L_lo"], W["L_hi"], W["a_iv"], W["d_v_iv"], M=256)
    t_saddle = time.time() - t0
    stat = {
        "alpha_B_star": mp.nstr(iv_mid(S["alp_iv"]), 22),
        "kappa_star": mp.nstr(iv_mid(S["kap_iv"]), 22),
        "z_B_star": mp.nstr(iv_mid(S["z_B_iv"]), 22),
    }
    print(f"stationary saddle: Krawczyk rho = {mp.nstr(S['krawczyk_rho'], 10)} ({t_saddle:.2f}s)")
    printed_ok = True
    for k in ("alpha_B_star", "kappa_star", "z_B_star"):
        ok = (stat[k] == PRINTED[k])
        printed_ok = printed_ok and ok
        print(f"  {k:13s} = {stat[k]}   printed {PRINTED[k]}   {'MATCH' if ok else 'DIFF'}")

    # 2. Sensitivity quadtree: L_var, L_cov over the profit-feasible region.
    t1 = time.time()
    o1 = certify_sensitivity_quadtree_strict(
        W["L_lo"], W["L_hi"], Iv_lo, Iv_hi, P,
        target_var=mp.mpf("3.5"), target_cov=mp.mpf("3.0"),
        min_size_s="1e-4", max_leaves=15000,
    )
    t_sens = time.time() - t1
    assert o1["counts"]["OPEN"] == 0, "sensitivity quadtree left undecided boxes"
    L_var_ub = iv.mpf(o1["max_Sv_ub"])
    L_cov_ub = iv.mpf(o1["max_Sc_ub"])
    n_boxes = sum(o1["counts"].values())
    print(f"sensitivity quadtree: {n_boxes} boxes, OPEN = 0 ({t_sens:.2f}s)")
    print(f"  L_var <= {mp.nstr(o1['max_Sv_ub'], 18)}   L_cov <= {mp.nstr(o1['max_Sc_ub'], 18)}")

    # 3. Tail bounds and outer upper bound.
    a_iv, d_v_iv, l_v_iv = W["a_iv"], W["d_v_iv"], W["l_v_iv"]
    sz_iv, T_iv = W["sz_iv"], W["T_iv"]
    Sig_theta_iv = W["Sig_iv"] / (2 * a_iv)
    sx_max_iv = iv.sqrt(2 * T_iv * (W["L_hi_iv"] - W["thresh_iv"]))
    cp, cm = S["c_plus_iv"], S["c_minus_iv"]
    E_star_slow = (cp ** 2) / (2 * a_iv)
    E_star_fast = (cm ** 2) / (2 * d_v_iv)
    E_star_cross = (2 * cp * cm) / (a_iv + d_v_iv)
    E_star = E_star_slow + E_star_fast + E_star_cross
    assert E_star.a > 0
    E_kv_slow = (l_v_iv ** 2) / (2 * a_iv)
    E_kv_fast = (l_v_iv ** 2) / (2 * d_v_iv)
    M_Delta_iv = iv.sqrt(Sig_theta_iv) + iv.sqrt(E_kv_slow + E_kv_fast)
    m_outer_iv = iv.mpf(args.m_outer)
    assert m_outer_iv.a > 0

    def tail(L_iv):
        L2_s = iv.sqrt(E_star_slow * iv.exp(-2 * a_iv * L_iv) + E_star_fast * iv.exp(-2 * d_v_iv * L_iv))
        L1_s = (abs(cp) / a_iv) * iv.exp(-a_iv * L_iv) + (abs(cm) / d_v_iv) * iv.exp(-d_v_iv * L_iv)
        L2_kv = iv.sqrt(E_kv_slow * iv.exp(-2 * a_iv * L_iv) + E_kv_fast * iv.exp(-2 * d_v_iv * L_iv))
        L1_kv = (l_v_iv / a_iv) * iv.exp(-a_iv * L_iv) + (l_v_iv / d_v_iv) * iv.exp(-d_v_iv * L_iv)
        ic_amp = iv.sqrt(Sig_theta_iv) * iv.exp(-a_iv * L_iv)
        ec = M_Delta_iv * ((sz_iv * L2_s + sx_max_iv * L1_s) / iv.sqrt(E_star))
        tk = sz_iv * L2_kv + sx_max_iv * L1_kv + ic_amp
        ev = 2 * M_Delta_iv * tk + tk * tk
        return ev, ec, L_var_ub * ev + L_cov_ub * ec

    def outer(H):
        ev, ec, dD = tail(iv.mpf(H) / 2)
        return -m_outer_iv + dD, ev, ec, dD

    o159, ev159, ec159, dD159 = outer(159)
    o160, ev160, ec160, dD160 = outer(160)
    ub159, ub160 = mp.mpf(o159.b), mp.mpf(o160.b)
    lb159 = mp.mpf(o159.a)
    print(f"m_outer (input) = {args.m_outer}")
    print(f"  H=159: transfer term in [{mp.nstr(mp.mpf(dD159.a), 15)}, {mp.nstr(mp.mpf(dD159.b), 15)}]"
          f"  outer UB = {mp.nstr(ub159, 15)}")
    print(f"  H=160: transfer term in [{mp.nstr(mp.mpf(dD160.a), 15)}, {mp.nstr(mp.mpf(dD160.b), 15)}]"
          f"  outer UB = {mp.nstr(ub160, 15)}")

    h_lo, h_hi = (int(s) for s in args.h_scan.split(","))
    scan = {H: mp.mpf(outer(H)[0].b) for H in range(h_lo, h_hi + 1)}
    neg = [H for H, u in scan.items() if u < 0]
    monotone = all(scan[H + 1] < scan[H] for H in range(h_lo, h_hi))
    H_min = min(neg) if neg else None
    # Largest m_outer that would still leave H = 159 undecided, and smallest that decides H = 160.
    m_crit_159 = mp.mpf(dD159.b)
    m_crit_160 = mp.mpf(dD160.b)

    split_ok = (ub159 > 0) and (ub160 < 0) and (H_min == 160) and monotone
    result = {
        "script": "repro_g4_h159_h160.py",
        "mpmath": mp.__version__, "python": sys.version.split()[0], "dps": int(mp.iv.dps),
        "stationary": {**stat, "krawczyk_rho": mp.nstr(S["krawczyk_rho"], 10),
                       "matches_printed_constants": printed_ok},
        "sensitivity_quadtree": {
            "counts": o1["counts"], "OPEN": o1["counts"]["OPEN"],
            "L_var_iv": [mp.nstr(o1["max_Sv_lb"], 18), mp.nstr(o1["max_Sv_ub"], 18)],
            "L_cov_iv": [mp.nstr(o1["max_Sc_lb"], 18), mp.nstr(o1["max_Sc_ub"], 18)],
            "runtime_sec": round(t_sens, 3),
        },
        "kernel_energy": {
            "E_star_slow": mp.nstr(iv_mid(E_star_slow), 15), "E_star_fast": mp.nstr(iv_mid(E_star_fast), 15),
            "E_star_cross": mp.nstr(iv_mid(E_star_cross), 15), "E_star_exact": mp.nstr(iv_mid(E_star), 15),
        },
        "m_outer_input": args.m_outer,
        "m_outer_is_recorded_constant": args.m_outer == M_OUTER_RECORDED,
        "eps_var_159_b": mp.nstr(mp.mpf(ev159.b), 15), "eps_cov_159_b": mp.nstr(mp.mpf(ec159.b), 15),
        "eps_var_160_b": mp.nstr(mp.mpf(ev160.b), 15), "eps_cov_160_b": mp.nstr(mp.mpf(ec160.b), 15),
        "transfer_term_159_b": mp.nstr(m_crit_159, 15),
        "transfer_term_160_b": mp.nstr(m_crit_160, 15),
        "max_outer_D_ub_159_b": mp.nstr(ub159, 15),
        "max_outer_D_ub_159_a": mp.nstr(lb159, 15),
        "max_outer_D_ub_160_b": mp.nstr(ub160, 15),
        "scan_outer_ub": {str(H): mp.nstr(u, 12) for H, u in scan.items()},
        "scan_monotone_decreasing": monotone,
        "smallest_H_with_negative_outer_ub": H_min,
        "split_159_positive_160_negative": bool(split_ok),
        "m_outer_window_for_split": [mp.nstr(m_crit_160, 15), mp.nstr(m_crit_159, 15)],
    }

    cmp_ok = None
    if args.record and os.path.exists(args.record):
        with open(args.record) as fp:
            rec = json.load(fp)
        r3, r1 = rec["H2_O3_exact_cross_term"], rec["H2_O1_strict"]
        pairs = [
            ("max_outer_D_ub_159_b", result["max_outer_D_ub_159_b"], r3["max_outer_D_ub_159_b"]),
            ("max_outer_D_ub_160_b", result["max_outer_D_ub_160_b"], r3["max_outer_D_ub_160_b"]),
            ("eps_var_160_b", result["eps_var_160_b"], r3["eps_var_160_b"]),
            ("eps_cov_160_exact_b", result["eps_cov_160_b"], r3["eps_cov_160_exact_b"]),
            ("L_var_iv.b", result["sensitivity_quadtree"]["L_var_iv"][1], r1["L_var_iv"][1]),
            ("L_cov_iv.b", result["sensitivity_quadtree"]["L_cov_iv"][1], r1["L_cov_iv"][1]),
            ("L_var_iv.a", result["sensitivity_quadtree"]["L_var_iv"][0], r1["L_var_iv"][0]),
            ("L_cov_iv.a", result["sensitivity_quadtree"]["L_cov_iv"][0], r1["L_cov_iv"][0]),
            ("O1 counts", result["sensitivity_quadtree"]["counts"], r1["counts"]),
            ("E_star_exact", result["kernel_energy"]["E_star_exact"], rec["audit_findings"][0]["E_star_exact"]),
            ("H0_star", H_min, r3["H0_star_unconditional"]),
        ]
        print(f"comparison with {args.record}:")
        cmp_rows = []
        cmp_ok = True
        for name, mine, theirs in pairs:
            ok = (mine == theirs)
            cmp_ok = cmp_ok and ok
            cmp_rows.append({"field": name, "recomputed": mine, "record": theirs, "identical": ok})
            print(f"  {name:22s} {str(mine):>26s}  {str(theirs):>26s}  {'IDENTICAL' if ok else 'DIFF'}")
        result["record"] = args.record
        result["record_comparison"] = cmp_rows
        if args.m_outer != M_OUTER_RECORDED:
            print("  (m_outer differs from the recorded constant: the two outer bounds are not expected to coincide)")
    else:
        print("record absent: comparison skipped")
    result["record_match_all"] = cmp_ok
    result["runtime_sec"] = round(time.time() - t0, 3)

    with open(args.out, "w") as fp:
        json.dump(result, fp, indent=2)
    print(f"smallest H in [{h_lo}, {h_hi}] with negative outer UB: {H_min} (scan monotone: {monotone})")
    print(f"split holds iff m_outer in ({mp.nstr(m_crit_160, 12)}, {mp.nstr(m_crit_159, 12)})")
    print(f"SPLIT 159 > 0 > 160: {'PASS' if split_ok else 'FAIL'}; runtime {result['runtime_sec']}s; wrote {args.out}")
    # A difference from the record or from the printed constants is a failure, except that a
    # different --m-outer legitimately changes the two outer bounds.
    compare_ok = cmp_ok is not False or args.m_outer != M_OUTER_RECORDED
    if not (compare_ok and printed_ok):
        print("FAIL: differs from the record or from the printed constants")
    sys.exit(0 if (split_ok and compare_ok and printed_ok) else 1)


if __name__ == "__main__":
    main()
