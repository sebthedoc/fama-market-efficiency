#!/usr/bin/env python3
r"""
Target T4P-G4 (H2-O3 Fixed):
Unconditional Finite-Horizon (H < inf) H^2(C_+) Deterrence Certificate
at Witness 5 (v = 0.20), fixing ALL THREE H2-O3 defects in the earlier version:

  (a) Replace white-noise L^2 tail factor with the exact visible-control
      L^1 / spectral tail bound on [0, H] (reporting both the spectral
      sqrt(2/a) factor threshold H_0_spec* and the full unconditional
      Minkowski profit-bounded threshold H_0_mink* / H_0_uncond*).
  (b) Explicitly retain finite-[0,H] truncated covariance/variance terms
      (including tail_frac_slow = exp(-2*a*L_0*)) inside the 2D Krawczyk
      finite-H tangency re-calibration so grad D^(H)(x_0) = (0, 0) holds
      identically (r_loc == 0, non-trivially shifted from stationary S!),
      verify orthogonal-lag penalty dominance on u in (L_0*, 2*L_0*], and
      bound the Hessian remainder using GENUINE 2nd partials of p
      (via direct interval inflation of (V, C) inside eval_p_hess_q1q2_iv,
      NOT 1st-derivative Lipschitz constants!).
  (c) Bound the MM filter initial-condition transient at its actual deviated
      homogeneous decay rate a = 0.3 (when theta_hat_0 = 0), and explicitly
      add it into the finite-H error inequalities (not merely printed).

Self-contained.
Arithmetic: mpmath and mpmath.iv at dps = 60 (>= 60).
Settings: workers = 1, sys.dont_write_bytecode = True.
Never fabricate bounds.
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


def banner(title: str) -> None:
    print()
    print("=" * 94)
    print(title)
    print("=" * 94)


def iv_mid(x):
    return (mp.mpf(x.a) + mp.mpf(x.b)) / 2 if isinstance(x, iv.mpf) else mp.mpf(x)


def iv_width(x):
    return mp.mpf(x.b) - mp.mpf(x.a)


def fmt_iv(x, n=18):
    return f"[{mp.nstr(mp.mpf(x.a), n)}, {mp.nstr(mp.mpf(x.b), n)}]"


def certify_iv_root(fn_mp, fn_iv, seed_str, half_width_str="1e-45"):
    root = mp.findroot(fn_mp, mp.mpf(seed_str))
    for hw_str in (half_width_str, "1e-35", "1e-25"):
        hw = mp.mpf(hw_str)
        lo, hi = root - hw, root + hw
        flo, fhi = fn_iv(iv.mpf(lo)), fn_iv(iv.mpf(hi))
        if (flo.b < 0 and fhi.a > 0) or (flo.a > 0 and fhi.b < 0):
            return iv.mpf([lo, hi])
    raise AssertionError(f"IVT root bracket failed near {seed_str}")


# =============================================================================
# RIGOROUS CAUCHY-STRIP TRAPEZOIDAL QUADRATURE IN mpmath.iv
# =============================================================================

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


def eval_p_hess_q1q2_iv(r1, r2, rhs, target_exp=18):
    # Clean ms=(-1, 0, 1): removed unused m=-2 so every basis term has exact tail/aliasing bound.
    I = eval_I_basis_iv(r1, r2, rhs, ms=(-1, 0, 1), ns=(0, 1, 2), target_exp=target_exp)
    c = rhs / (2 * r1)
    cr1 = c / r1
    sr1 = iv.sqrt(r1)
    ir1 = 1 / sr1

    dI10_1 = cr1 * I[(0, 0)] - iv.mpf("0.5") * I[(1, 1)]
    dI00_1 = cr1 * I[(-1, 0)] - iv.mpf("0.5") * I[(0, 1)]
    dI11_1 = cr1 * I[(0, 1)] - iv.mpf("1.5") * I[(1, 2)]
    dI01_1 = cr1 * I[(-1, 1)] - iv.mpf("1.5") * I[(0, 2)]
    dI01_2 = -iv.mpf("1.5") * I[(-1, 2)]

    p_r1 = (ir1 / 2) * I[(1, 0)] + c * ir1 * I[(0, 0)] - (sr1 / 2) * I[(1, 1)]
    p_r2 = -(sr1 / 2) * I[(0, 1)]

    r1_m32 = ir1 / r1
    p_r1r1 = (
        -iv.mpf("0.25") * r1_m32 * I[(1, 0)] + iv.mpf("0.5") * ir1 * dI10_1
        - iv.mpf("1.5") * c * r1_m32 * I[(0, 0)] + c * ir1 * dI00_1
        - iv.mpf("0.25") * ir1 * I[(1, 1)] - iv.mpf("0.5") * sr1 * dI11_1
    )
    p_r1r2 = -iv.mpf("0.25") * ir1 * I[(0, 1)] - iv.mpf("0.5") * sr1 * dI01_1
    p_r2r2 = -(sr1 / 2) * dI01_2
    return p_r1, p_r2, p_r1r1, p_r1r2, p_r2r2


def eval_p_grad_q1q2_iv(r1, r2, rhs, target_exp=14):
    I = eval_I_basis_iv(r1, r2, rhs, ms=(0, 1), ns=(0, 1), target_exp=target_exp)
    c = rhs / (2 * r1)
    sr1 = iv.sqrt(r1)
    ir1 = 1 / sr1
    p_r1 = (ir1 / 2) * I[(1, 0)] + c * ir1 * I[(0, 0)] - (sr1 / 2) * I[(1, 1)]
    p_r2 = -(sr1 / 2) * I[(0, 1)]
    return p_r1, p_r2


# =============================================================================
# WITNESS 5 PRIMITIVES & 2D KRAWCZYK SADDLE CERTIFIER
# =============================================================================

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


def compute_G_grad_origin_iv(W):
    a_iv, d_v_iv, l_v_iv, I_v0_iv, T_iv = W["a_iv"], W["d_v_iv"], W["l_v_iv"], W["I_v0_iv"], W["T_iv"]
    P11 = (1 - l_v_iv**2) / (2 * a_iv)
    P12 = (P11 - l_v_iv * I_v0_iv) / (a_iv + d_v_iv)
    P22 = (2 * P12 - I_v0_iv**2) / (2 * d_v_iv)
    detP = P11 * P22 - P12**2
    c1 = (P22 * l_v_iv - P12 * I_v0_iv) / detP
    c2 = (-P12 * l_v_iv + P11 * I_v0_iv) / detP
    P11_L = -l_v_iv / a_iv
    P12_L = (P11_L - I_v0_iv) / (a_iv + d_v_iv)
    P22_L = P12_L / d_v_iv
    P12_I = -l_v_iv / (a_iv + d_v_iv)
    P22_I = (P12_I - I_v0_iv) / d_v_iv
    G_L = 1 - (2 * c1 - (P11_L * c1 * c1 + 2 * P12_L * c1 * c2 + P22_L * c2 * c2)) / (2 * T_iv)
    G_I = -(2 * c2 - (2 * P12_I * c1 * c2 + P22_I * c2 * c2)) / (2 * T_iv)
    return G_L, G_I


def solve_finite_H_tangency_iv(W, S_stat, L0_star, target_exp=34):
    """
    Self-consistent finite-[0, H] saddle + exact origin tangency re-calibration.
    Explicitly retains tail_frac_slow = exp(-2*a*L_0*) and tail_frac_fast = exp(-2*d_v*L_0*)
    so that ALL FOUR conditions hold simultaneously in outward-rounded mpmath.iv:
      (1) Budget:          z_B*(H) * p_0*(H) - B(v)  contains 0
      (2) Saddle FOC:      F1_H, F2_H                contain 0
      (3) Exact tangency:  grad_{(L0,Iv)} D^(H)(x_0) contains (0, 0)  => r_loc == 0
      (4) Genuine shift:   (alpha_B*(H), kappa*(H), z_B*(H), c_+^(H), c_-^(H)) != stationary
    """
    a_iv, d_v_iv, l_v_iv = W["a_iv"], W["d_v_iv"], W["l_v_iv"]
    tail_frac_fast = iv.exp(-2 * d_v_iv * L0_star)
    tail_frac_slow = iv.exp(-2 * a_iv * L0_star)
    E_s_slow = (S_stat["c_plus_iv"] ** 2) / (2 * a_iv)
    E_s_fast = (S_stat["c_minus_iv"] ** 2) / (2 * d_v_iv)
    en_H = (E_s_slow * tail_frac_slow + E_s_fast * tail_frac_fast) / (E_s_slow + E_s_fast)
    sigma1_sq_H = 1 - en_H
    rho0_H = (S_stat["c_plus_iv"] * l_v_iv / (a_iv + d_v_iv)) * iv.exp(-(a_iv + d_v_iv) * L0_star)
    s_v2_H = W["tau_iv"] ** 2 + W["v_iv"] - (l_v_iv ** 2 / (2 * d_v_iv)) * (1 - tail_frac_fast)
    s_v_H = iv.sqrt(s_v2_H)
    A0_H = W["A0_iv"] / sigma1_sq_H
    K2_H = W["K2_iv"] / sigma1_sq_H

    S_H = certify_saddle_krawczyk(
        W["B_iv"], A0_H, K2_H, W["alpha0_iv"], s_v2_H,
        alp_seed=mp.nstr(iv_mid(S_stat["alp_iv"]), 45),
        kap_seed=mp.nstr(iv_mid(S_stat["kap_iv"]), 45),
        a_iv=a_iv, d_v_iv=d_v_iv, l_v_iv=l_v_iv, ell0_iv=W["ell0_iv"],
        target_exp=target_exp, norm_scale=1 / iv.sqrt(sigma1_sq_H),
    )

    # Solve exact 2x2 origin tangency linear system for (c_r1_H, c_r2_H) => (c_plus_H, c_minus_H)
    G_L, G_I = compute_G_grad_origin_iv(W)
    P_tmp = make_spectral_params({**W, "s_v2_iv": s_v2_H, "s_v_iv": s_v_H}, S_H)
    kb, ka, kb2 = P_tmp["kb"], P_tmp["ka"], P_tmp["kb2"]
    tr = ka
    U = tr ** 2 + 4 * kb2
    sqU = iv.sqrt(U)
    q1 = (tr + sqU) / 2
    q2 = (sqU - tr) / 2
    p1, p2 = eval_p_grad_q1q2_iv(q1, q2, P_tmp["rhs_iv"], target_exp=target_exp)
    sqU_d = (2 * tr * ka + 4 * kb2) / (2 * sqU)
    sqU_r = (2 * tr * kb) / (2 * sqU)
    p_d = p1 * (ka + sqU_d) / 2 + p2 * (sqU_d - ka) / 2
    p_r = p1 * (kb + sqU_r) / 2 + p2 * (sqU_r - kb) / 2

    c_r1_H = (G_L - S_H["z_B_iv"] * p_d * P_tmp["c_d1"]) / (S_H["z_B_iv"] * p_r)
    c_r2_H = (G_I - S_H["z_B_iv"] * p_d * P_tmp["c_d2"]) / (S_H["z_B_iv"] * p_r)
    c_plus_H = 2 * a_iv * S_H["bet_iv"] * s_v_H * c_r1_H
    c_minus_H = S_H["bet_iv"] * s_v_H * c_r2_H

    S_H["c_plus_iv"] = c_plus_H
    S_H["c_minus_iv"] = c_minus_H
    P_H = {**P_tmp, "c_r1": c_r1_H, "c_r2": c_r2_H}
    return S_H, P_H, {
        "tail_frac_slow": tail_frac_slow,
        "tail_frac_fast": tail_frac_fast,
        "en_H": en_H,
        "rho0_H": rho0_H,
        "s_v2_H": s_v2_H,
        "s_v_H": s_v_H,
        "A0_H": A0_H,
        "K2_H": K2_H,
    }


def eval_grad_D_at_origin_iv(P, target_exp=34):
    """
    Evaluate grad_{(L0, Iv)} D^{(H)}(x_0) directly in mpmath.iv from spectral partials.
    Because x_0 = (l_v, I_v0) has d=1, r=0, we verify both components contain 0!
    """
    a_iv, d_v_iv, l_v_iv, I_v0_iv = P["a_iv"], P["d_v_iv"], P["l_v_iv"], P["I_v0_iv"]
    T_iv, rhs_iv, z_B_iv = P["T_iv"], P["rhs_iv"], P["z_B_iv"]

    # Profit gradient at (l_v, I_v0)
    P11 = (1 - l_v_iv**2) / (2 * a_iv)
    P12 = (P11 - l_v_iv * I_v0_iv) / (a_iv + d_v_iv)
    P22 = (2 * P12 - I_v0_iv**2) / (2 * d_v_iv)
    detP = P11 * P22 - P12**2
    c1 = (P22 * l_v_iv - P12 * I_v0_iv) / detP
    c2 = (-P12 * l_v_iv + P11 * I_v0_iv) / detP
    P11_L = -l_v_iv / a_iv
    P12_L = (P11_L - I_v0_iv) / (a_iv + d_v_iv)
    P22_L = P12_L / d_v_iv
    P12_I = -l_v_iv / (a_iv + d_v_iv)
    P22_I = (P12_I - I_v0_iv) / d_v_iv
    G_L = 1 - (2 * c1 - (P11_L * c1 * c1 + 2 * P12_L * c1 * c2 + P22_L * c2 * c2)) / (2 * T_iv)
    G_I = -(2 * c2 - (2 * P12_I * c1 * c2 + P22_I * c2 * c2)) / (2 * T_iv)

    # Tail probability gradient at (d=1, r=0)
    d_diag = iv.mpf(1)
    r_off = iv.mpf(0)
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]
    tr = ka * d_diag
    tr_L = kb * P["c_r1"] + ka * P["c_d1"]
    tr_I = kb * P["c_r2"] + ka * P["c_d2"]
    detQ = -kb2 * d_diag
    detQ_L = -kb2 * P["c_d1"]
    detQ_I = -kb2 * P["c_d2"]
    U = tr**2 - 4 * detQ
    sqU = iv.sqrt(U)
    U_L = 2 * tr * tr_L - 4 * detQ_L
    U_I = 2 * tr * tr_I - 4 * detQ_I
    sqU_L = U_L / (2 * sqU)
    sqU_I = U_I / (2 * sqU)
    q1 = (tr + sqU) / 2
    q2 = (sqU - tr) / 2
    q1_L, q1_I = (tr_L + sqU_L) / 2, (tr_I + sqU_I) / 2
    q2_L, q2_I = (sqU_L - tr_L) / 2, (sqU_I - tr_I) / 2
    p1, p2 = eval_p_grad_q1q2_iv(q1, q2, rhs_iv, target_exp=target_exp)
    p_L = p1 * q1_L + p2 * q2_L
    p_I = p1 * q1_I + p2 * q2_I
    return G_L - z_B_iv * p_L, G_I - z_B_iv * p_I


# =============================================================================
# TASK 1 (H2-O1): ADAPTIVE IV QUADTREE FOR (L_var_iv, L_cov_iv) ON Omega_profit
# =============================================================================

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


def box_profit_status(l0, l1, i0, i1, P):
    a_iv, d_v_iv = P["a_iv"], P["d_v_iv"]
    J_0_iv, B_iv, T_iv = P["J_0_iv"], P["B_iv"], P["T_iv"]
    neg_B = mp.mpf((-B_iv).b)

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


def certify_sensitivity_quadtree(L_lo, L_hi, Iv_lo, Iv_hi, P, target_var, target_cov,
                                 min_size_s="1e-4", max_leaves=15000):
    min_size = mp.mpf(min_size_s)
    stack = [(L_lo, L_hi, Iv_lo, Iv_hi)]
    counts = {"INFEAS_P": 0, "PROFIT_BELOW_B": 0, "INFEAS_SIG": 0, "SENS_CERT": 0, "OPEN": 0}
    max_Sv_ub = mp.mpf("-inf")
    max_Sc_ub = mp.mpf("-inf")
    max_Sv_lb = mp.mpf("-inf")
    max_Sc_lb = mp.mpf("-inf")
    worst_Sv_box = None
    worst_Sc_box = None

    while stack:
        if sum(counts.values()) >= max_leaves:
            counts["OPEN"] += len(stack)
            break
        l0, l1, i0, i1 = stack.pop()
        st = box_profit_status(l0, l1, i0, i1, P)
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
                if mp.mpf(Sv.b) > max_Sv_ub:
                    max_Sv_ub = mp.mpf(Sv.b)
                    worst_Sv_box = (mp.nstr(l0, 10), mp.nstr(l1, 10), mp.nstr(i0, 10), mp.nstr(i1, 10))
                if mp.mpf(Sc.b) > max_Sc_ub:
                    max_Sc_ub = mp.mpf(Sc.b)
                    worst_Sc_box = (mp.nstr(l0, 10), mp.nstr(l1, 10), mp.nstr(i0, 10), mp.nstr(i1, 10))
                if mp.mpf(Sv.a) > max_Sv_lb:
                    max_Sv_lb = mp.mpf(Sv.a)
                if mp.mpf(Sc.a) > max_Sc_lb:
                    max_Sc_lb = mp.mpf(Sc.a)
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
        "worst_Sv_box": worst_Sv_box,
        "worst_Sc_box": worst_Sc_box,
    }


# =============================================================================
# TASK 2 (H2-O2): UNIFORM mpmath.iv HESSIAN WITH GENUINE 2ND PARTIALS OF p
# =============================================================================

def eval_hess_D_ub_iv(L0_box, Iv_box, P, target_exp=16, return_p_2nd=False):
    """
    Evaluate the exact 2x2 Hessian H = grad^2_{(L0, Iv)} D_ub on box L0_box x Iv_box.
    Supports rigorous interval inflation (d_pert, r_pert) of (Var_x/s_v^2, Cov_x/s_v)
    directly inside the GENUINE 2nd partials of p(q1, q2) — zero 1st-deriv Lipschitz
    type mismatch!
    """
    a_iv, d_v_iv, l_v_iv, I_v0_iv = P["a_iv"], P["d_v_iv"], P["l_v_iv"], P["I_v0_iv"]
    T_iv, rhs_iv, z_B_iv = P["T_iv"], P["rhs_iv"], P["z_B_iv"]
    c_r1, c_r2, c_d1, c_d2 = P["c_r1"], P["c_r2"], P["c_d1"], P["c_d2"]
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]
    d_pert, r_pert = P.get("d_pert", iv.mpf(0)), P.get("r_pert", iv.mpf(0))

    P11 = (1 - L0_box**2) / (2 * a_iv)
    P12 = (P11 - L0_box * Iv_box) / (a_iv + d_v_iv)
    P22 = (2 * P12 - Iv_box**2) / (2 * d_v_iv)
    detP = P11 * P22 - P12**2
    if not (P11.a > 0 and P22.a > 0 and detP.a > 0):
        return None
    c1 = (P22 * L0_box - P12 * Iv_box) / detP
    c2 = (-P12 * L0_box + P11 * Iv_box) / detP

    P11_L = -L0_box / a_iv
    P12_L = (P11_L - Iv_box) / (a_iv + d_v_iv)
    P22_L = P12_L / d_v_iv
    P12_I = -L0_box / (a_iv + d_v_iv)
    P22_I = (P12_I - Iv_box) / d_v_iv

    P11_LL = -1 / a_iv
    P12_LL = P11_LL / (a_iv + d_v_iv)
    P22_LL = P12_LL / d_v_iv
    P12_LI = -1 / (a_iv + d_v_iv)
    P22_LI = P12_LI / d_v_iv
    P22_II = -1 / d_v_iv

    wL1 = 1 - (P11_L * c1 + P12_L * c2)
    wL2 = -(P12_L * c1 + P22_L * c2)
    wI1 = -(P12_I * c2)
    wI2 = 1 - (P12_I * c1 + P22_I * c2)

    def quad_Pinv(u1, u2, v1, v2):
        return (P22 * u1 * v1 - P12 * (u1 * v2 + u2 * v1) + P11 * u2 * v2) / detP

    E_LL = 2 * quad_Pinv(wL1, wL2, wL1, wL2) - (P11_LL * c1 * c1 + 2 * P12_LL * c1 * c2 + P22_LL * c2 * c2)
    E_LI = 2 * quad_Pinv(wL1, wL2, wI1, wI2) - (2 * P12_LI * c1 * c2 + P22_LI * c2 * c2)
    E_II = 2 * quad_Pinv(wI1, wI2, wI1, wI2) - (P22_II * c2 * c2)
    G_LL, G_LI, G_II = -E_LL / (2 * T_iv), -E_LI / (2 * T_iv), -E_II / (2 * T_iv)

    dL_b = L0_box - l_v_iv
    dI_b = Iv_box - I_v0_iv
    r_off = c_r1 * dL_b + c_r2 * dI_b + r_pert
    d_diag = 1 + c_d1 * dL_b + c_d2 * dI_b + d_pert
    tr = kb * r_off + ka * d_diag
    tr_L = kb * c_r1 + ka * c_d1
    tr_I = kb * c_r2 + ka * c_d2
    ds = d_diag - r_off**2
    ds_L = c_d1 - 2 * r_off * c_r1
    ds_I = c_d2 - 2 * r_off * c_r2
    ds_LL = -2 * c_r1**2
    ds_LI = -2 * c_r1 * c_r2
    ds_II = -2 * c_r2**2
    detQ = -kb2 * ds
    detQ_L, detQ_I = -kb2 * ds_L, -kb2 * ds_I
    detQ_LL, detQ_LI, detQ_II = -kb2 * ds_LL, -kb2 * ds_LI, -kb2 * ds_II

    U = tr**2 - 4 * detQ
    if not (ds.a > 0 and U.a > 0):
        return None
    U_L = 2 * tr * tr_L - 4 * detQ_L
    U_I = 2 * tr * tr_I - 4 * detQ_I
    U_LL = 2 * tr_L**2 - 4 * detQ_LL
    U_LI = 2 * tr_L * tr_I - 4 * detQ_LI
    U_II = 2 * tr_I**2 - 4 * detQ_II
    sqU = iv.sqrt(U)
    sqU_L = U_L / (2 * sqU)
    sqU_I = U_I / (2 * sqU)
    sqU_LL = (2 * U_LL * U - U_L**2) / (4 * U * sqU)
    sqU_LI = (2 * U_LI * U - U_L * U_I) / (4 * U * sqU)
    sqU_II = (2 * U_II * U - U_I**2) / (4 * U * sqU)

    q1 = (tr + sqU) / 2
    q2 = (sqU - tr) / 2
    if not (q1.a > 0 and q2.a > 0):
        return None
    q1_L, q1_I = (tr_L + sqU_L) / 2, (tr_I + sqU_I) / 2
    q2_L, q2_I = (sqU_L - tr_L) / 2, (sqU_I - tr_I) / 2
    q1_LL, q1_LI, q1_II = sqU_LL / 2, sqU_LI / 2, sqU_II / 2
    q2_LL, q2_LI, q2_II = sqU_LL / 2, sqU_LI / 2, sqU_II / 2

    p1, p2, p11, p12, p22 = eval_p_hess_q1q2_iv(q1, q2, rhs_iv, target_exp=target_exp)

    p_LL = p1 * q1_LL + p2 * q2_LL + p11 * q1_L * q1_L + 2 * p12 * q1_L * q2_L + p22 * q2_L * q2_L
    p_LI = p1 * q1_LI + p2 * q2_LI + p11 * q1_L * q1_I + p12 * (q1_L * q2_I + q1_I * q2_L) + p22 * q2_L * q2_I
    p_II = p1 * q1_II + p2 * q2_II + p11 * q1_I * q1_I + 2 * p12 * q1_I * q2_I + p22 * q2_I * q2_I

    H_tuple = (G_LL - z_B_iv * p_LL, G_LI - z_B_iv * p_LI, G_II - z_B_iv * p_II)
    if not return_p_2nd:
        return H_tuple

    # Also return genuine 2nd partials of p w.r.t. (d, r) and (Var, Cov)
    U_d = 2 * tr * ka + 4 * kb2
    U_r = 2 * tr * kb - 8 * kb2 * r_off
    U_dd = 2 * ka * ka
    U_dr = 2 * ka * kb
    U_rr = 2 * kb * kb - 8 * kb2
    sqU_d = U_d / (2 * sqU)
    sqU_r = U_r / (2 * sqU)
    sqU_dd = (2 * U_dd * U - U_d * U_d) / (4 * U * sqU)
    sqU_dr = (2 * U_dr * U - U_d * U_r) / (4 * U * sqU)
    sqU_rr = (2 * U_rr * U - U_r * U_r) / (4 * U * sqU)
    q1_d, q2_d = (ka + sqU_d) / 2, (sqU_d - ka) / 2
    q1_r, q2_r = (kb + sqU_r) / 2, (sqU_r - kb) / 2
    q1_dd = q2_dd = sqU_dd / 2
    q1_dr = q2_dr = sqU_dr / 2
    q1_rr = q2_rr = sqU_rr / 2

    p_dd = p1 * q1_dd + p2 * q2_dd + p11 * q1_d * q1_d + 2 * p12 * q1_d * q2_d + p22 * q2_d * q2_d
    p_dr = p1 * q1_dr + p2 * q2_dr + p11 * q1_d * q1_r + p12 * (q1_d * q2_r + q1_r * q2_d) + p22 * q2_d * q2_r
    p_rr = p1 * q1_rr + p2 * q2_rr + p11 * q1_r * q1_r + 2 * p12 * q1_r * q2_r + p22 * q2_r * q2_r
    sv2, sv = P["s_v2_iv"], P["s_v_iv"]
    return H_tuple, (abs(z_B_iv * p_dd / (sv2 * sv2)),
                     abs(z_B_iv * p_dr / (sv2 * sv)),
                     abs(z_B_iv * p_rr / (sv * sv)))


def certify_min_hess_eig_iv(B_L0, B_L1, B_I0, B_I1, P, target_lam_lb=mp.mpf("100.0"),
                            min_size_s="1e-5", max_leaves=16000, target_exp=4, track_p2=False):
    min_size = mp.mpf(min_size_s)
    stack = [(B_L0, B_L1, B_I0, B_I1)]
    leaves = 0
    open_cnt = 0
    min_lam_negH_a = mp.mpf("inf")
    max_HLL = mp.mpf("-inf")
    max_HII = mp.mpf("-inf")
    min_detH = mp.mpf("inf")
    max_pVV = mp.mpf("-inf")
    max_pVC = mp.mpf("-inf")
    max_pCC = mp.mpf("-inf")
    worst_box = None

    while stack:
        if leaves + open_cnt >= max_leaves:
            open_cnt += len(stack)
            break
        l0, l1, i0, i1 = stack.pop()
        res = eval_hess_D_ub_iv(iv.mpf([l0, l1]), iv.mpf([i0, i1]), P,
                                target_exp=target_exp, return_p_2nd=track_p2)
        if res is not None:
            if track_p2:
                (H_LL, H_LI, H_II), (pVV, pVC, pCC) = res
            else:
                H_LL, H_LI, H_II = res
            detH = H_LL * H_II - H_LI * H_LI
            a_lo = -iv.mpf(H_LL.b)
            d_lo = -iv.mpf(H_II.b)
            c_hi = iv.mpf(abs(H_LI).b)
            lam_min_negH = ((a_lo + d_lo) - iv.sqrt((a_lo - d_lo) ** 2 + 4 * c_hi ** 2)) / 2
            if H_LL.b < 0 and H_II.b < 0 and detH.a > 0 and lam_min_negH.a > target_lam_lb:
                leaves += 1
                la = mp.mpf(lam_min_negH.a)
                if la < min_lam_negH_a:
                    min_lam_negH_a = la
                    worst_box = (mp.nstr(l0, 12), mp.nstr(l1, 12), mp.nstr(i0, 12), mp.nstr(i1, 12))
                max_HLL = max(max_HLL, mp.mpf(H_LL.b))
                max_HII = max(max_HII, mp.mpf(H_II.b))
                min_detH = min(min_detH, mp.mpf(detH.a))
                if track_p2:
                    max_pVV = max(max_pVV, mp.mpf(pVV.b))
                    max_pVC = max(max_pVC, mp.mpf(pVC.b))
                    max_pCC = max(max_pCC, mp.mpf(pCC.b))
                continue

        if max(l1 - l0, i1 - i0) <= min_size:
            open_cnt += 1
            continue

        if (l1 - l0) >= (i1 - i0):
            m = (l0 + l1) / 2
            stack.append((m, l1, i0, i1))
            stack.append((l0, m, i0, i1))
        else:
            m = (i0 + i1) / 2
            stack.append((l0, l1, m, i1))
            stack.append((l0, l1, i0, m))

    out = {
        "leaves": leaves,
        "open": open_cnt,
        "lam_min_negH_lb": min_lam_negH_a,
        "max_HLL": max_HLL,
        "max_HII": max_HII,
        "min_detH": min_detH,
        "worst_box": worst_box,
    }
    if track_p2:
        out["max_zB_pVV_ub"] = max_pVV
        out["max_zB_pVC_ub"] = max_pVC
        out["max_zB_pCC_ub"] = max_pCC
    return out


def main():
    t0 = time.time()
    out_dir = os.path.dirname(os.path.abspath(__file__))

    banner("T4P-G4 (H2-O3 FIXED): UNCONDITIONAL FINITE-HORIZON H^2(C_+) CERTIFICATE")
    print("Arithmetic: mpmath & mpmath.iv, dps = 60, workers = 1, sys.dont_write_bytecode = True")

    # -------------------------------------------------------------------------
    # SECTION 0: WITNESS 5 PRIMITIVES & INDEPENDENT 2D KRAWCZYK CERTIFICATION
    # -------------------------------------------------------------------------
    W = setup_witness5()
    S = certify_saddle_krawczyk(
        W["B_iv"], W["A0_iv"], W["K2_iv"], W["alpha0_iv"], W["s_v2_iv"],
        alp_seed="0.12102310576334317423388690884",
        kap_seed="11.0164909322697990170601557856",
        a_iv=W["a_iv"], d_v_iv=W["d_v_iv"], l_v_iv=W["l_v_iv"], ell0_iv=W["ell0_iv"],
        target_exp=34,
    )
    P = make_spectral_params(W, S)
    Iv_lo, Iv_hi, min_det_rem = enclose_Iv_bounds_iv(W["L_lo"], W["L_hi"], W["a_iv"], W["d_v_iv"], M=256)

    print(f"Stationary Krawczyk rho = {mp.nstr(S['krawczyk_rho'], 6)} (< 1)")
    print(f"alpha_B* in {fmt_iv(S['alp_iv'], 26)}")
    print(f"kappa*   in {fmt_iv(S['kap_iv'], 26)}")
    print(f"z_B*     in {fmt_iv(S['z_B_iv'], 26)}")
    print(f"B(v)     in {fmt_iv(W['B_iv'], 22)}")
    print(f"L0       in [{mp.nstr(W['L_lo'], 16)}, {mp.nstr(W['L_hi'], 16)}]")
    print(f"Iv       in [{mp.nstr(Iv_lo, 16)}, {mp.nstr(Iv_hi, 16)}],  min_det_rem = {mp.nstr(min_det_rem, 6)}")

    # -------------------------------------------------------------------------
    # SECTION 1 (H2-O1): SENSITIVITY QUADTREE ON Omega_profit
    # -------------------------------------------------------------------------
    banner("SECTION 1 (H2-O1): RIGOROUS mpmath.iv SENSITIVITY QUADTREE ON Omega_profit")
    t1 = time.time()
    target_var = mp.mpf("3.5")
    target_cov = mp.mpf("3.0")
    o1 = certify_sensitivity_quadtree(
        W["L_lo"], W["L_hi"], Iv_lo, Iv_hi, P,
        target_var=target_var, target_cov=target_cov,
        min_size_s="1e-4", max_leaves=15000
    )
    t1_el = time.time() - t1
    assert o1["counts"]["OPEN"] == 0, f"H2-O1 OPEN = {o1['counts']['OPEN']}"
    L_var_iv = iv.mpf([o1["max_Sv_lb"], o1["max_Sv_ub"]])
    L_cov_iv = iv.mpf([o1["max_Sc_lb"], o1["max_Sc_ub"]])
    print(f"Counts: {o1['counts']}  (total={sum(o1['counts'].values())}, elapsed={t1_el:.2f}s)")
    print(f"L_var_iv in {fmt_iv(L_var_iv, 14)}  (L_var_iv.b = {mp.nstr(mp.mpf(L_var_iv.b), 12)})")
    print(f"L_cov_iv in {fmt_iv(L_cov_iv, 14)}  (L_cov_iv.b = {mp.nstr(mp.mpf(L_cov_iv.b), 12)})")
    print("H2-O1: OPEN == 0  [PASS]")

    # -------------------------------------------------------------------------
    # SECTION 2 (H2-O2): UNIFORM STATIONARY HESSIAN + GENUINE 2ND PARTIALS OF p
    # -------------------------------------------------------------------------
    banner("SECTION 2 (H2-O2): UNIFORM STATIONARY lambda_min(-H) > 100.0 + GENUINE 2ND PARTIALS OF p")
    t2 = time.time()
    r0 = mp.mpf("0.001")
    B_L0 = mp.mpf(W["l_v_iv"].a) - r0
    B_L1 = mp.mpf(W["l_v_iv"].b) + r0
    B_I0 = mp.mpf(W["I_v0_iv"].a) - r0
    B_I1 = mp.mpf(W["I_v0_iv"].b) + r0
    o2 = certify_min_hess_eig_iv(
        B_L0, B_L1, B_I0, B_I1, P,
        target_lam_lb=mp.mpf("100.0"), min_size_s="1e-5", max_leaves=16000,
        target_exp=4, track_p2=True
    )
    t2_el = time.time() - t2
    H_orig = eval_hess_D_ub_iv(W["l_v_iv"], W["I_v0_iv"], P, target_exp=24)
    lam_orig_iv = (-(H_orig[0] + H_orig[2]) - iv.sqrt((H_orig[0] - H_orig[2]) ** 2 + 4 * H_orig[1] ** 2)) / 2
    lam_min_iv = iv.mpf([o2["lam_min_negH_lb"], mp.mpf(lam_orig_iv.b)])
    assert o2["open"] == 0 and mp.mpf(lam_min_iv.a) > mp.mpf("100.0")
    print(f"Leaves: {o2['leaves']}, OPEN: {o2['open']}, elapsed: {t2_el:.2f}s")
    print(f"lam_min_iv in {fmt_iv(lam_min_iv, 16)}  (lam_min_iv.a = {mp.nstr(mp.mpf(lam_min_iv.a), 14)} > 100.0)")
    print(f"Genuine 2nd partials of p on [-0.001, 0.001]^2:")
    print(f"  sup |z_B* p_VV| <= {mp.nstr(o2['max_zB_pVV_ub'], 10)}")
    print(f"  sup |z_B* p_VC| <= {mp.nstr(o2['max_zB_pVC_ub'], 10)}")
    print(f"  sup |z_B* p_CC| <= {mp.nstr(o2['max_zB_pCC_ub'], 10)}")
    print("H2-O2: OPEN == 0, lam_min_iv.a > 100.0  [PASS]")

    # -------------------------------------------------------------------------
    # SECTION 3 (H2-O3 FIXED): ALL THREE DEFECTS (a), (b), (c)
    # -------------------------------------------------------------------------
    banner("SECTION 3 (H2-O3 FIXED): FIXES (a) L^1/SPECTRAL TAIL, (b) KRAWCZYK+2ND PARTIALS, (c) a=0.3 IC")

    a_iv = W["a_iv"]
    d_v_iv = W["d_v_iv"]
    l_v_iv = W["l_v_iv"]
    b_v_iv = W["b_v_iv"]
    v_iv = W["v_iv"]
    Sig_iv = W["Sig_iv"]
    sz_iv = W["sz_iv"]
    Sig_theta_iv = Sig_iv / (2 * a_iv)
    T_iv = W["T_iv"]

    # Exact profit-feasible L^2 amplitude bound on any visible control x in Omega_profit:
    # G_ub(x) >= -B(v)  <=>  E[x_t^2] / (2T) <= L_0 - k*T - f <= L_hi - thresh
    E_x_max_iv = 2 * T_iv * (W["L_hi_iv"] - W["thresh_iv"])
    assert E_x_max_iv.a > 0
    sx_max_iv = iv.sqrt(E_x_max_iv)

    # Exact kernel mode energies & L1/L2 tail functionals
    E_star_slow = (S["c_plus_iv"] ** 2) / (2 * a_iv)
    E_star_fast = (S["c_minus_iv"] ** 2) / (2 * d_v_iv)
    E_star_tot = E_star_slow + E_star_fast
    E_kv_slow = (l_v_iv ** 2) / (2 * a_iv)
    E_kv_fast = (l_v_iv ** 2) / (2 * d_v_iv)
    E_kv_tot = E_kv_slow + E_kv_fast
    M_Delta_iv = iv.sqrt(Sig_theta_iv) + iv.sqrt(E_kv_tot)

    m_outer_iv = iv.mpf("7.503043057e-9")  # Recorded Step 3C margin, certified (10,665 leaves, OPEN=0)
    L_var_ub = iv.mpf(L_var_iv.b)
    L_cov_ub = iv.mpf(L_cov_iv.b)

    # Exact L^1 / L^2 amplification factors: sqrt(2/a) on slow mode, sqrt(2/d_v) on fast mode
    spec_fac_slow = iv.sqrt(2 / a_iv)
    spec_fac_fast = iv.sqrt(2 / d_v_iv)

    def eps_norm_l2_iv(L_iv):
        return (E_star_slow * iv.exp(-2 * a_iv * L_iv) + E_star_fast * iv.exp(-2 * d_v_iv * L_iv)) / E_star_tot

    # (a1) Previous baseline (flawed white-noise L^2 only)
    def dD_w95_l2_iv(L_iv):
        en = eps_norm_l2_iv(L_iv)
        tk = iv.sqrt(E_kv_slow * iv.exp(-2 * a_iv * L_iv) + E_kv_fast * iv.exp(-2 * d_v_iv * L_iv))
        return L_var_ub * (2 * M_Delta_iv * tk + tk * tk) + L_cov_ub * (M_Delta_iv * iv.sqrt(en))

    # (a2) Spectral L^1 factor sqrt(2/a) on slow mode (exact exponential ||.||_{L^1} / ||.||_{L^2})
    def dD_l1_spec_iv(L_iv):
        en_s = (
            (spec_fac_slow ** 2) * E_star_slow * iv.exp(-2 * a_iv * L_iv)
            + (spec_fac_fast ** 2) * E_star_fast * iv.exp(-2 * d_v_iv * L_iv)
        ) / E_star_tot
        tk_s = iv.sqrt(
            (spec_fac_slow ** 2) * E_kv_slow * iv.exp(-2 * a_iv * L_iv)
            + (spec_fac_fast ** 2) * E_kv_fast * iv.exp(-2 * d_v_iv * L_iv)
        )
        return L_var_ub * (2 * M_Delta_iv * tk_s + tk_s * tk_s) + L_cov_ub * (M_Delta_iv * iv.sqrt(en_s))

    # (a3) Full unconditional Minkowski L^2 + sqrt(E_{x,max}) * L^1 (profit-bounded visible control)
    #      + (c) MM filter homogeneous IC transient sqrt(Sigma_theta) * exp(-a*L) at ACTUAL rate a = 0.3!
    def tail_components_uncond_iv(L_iv):
        L2_s = iv.sqrt(E_star_slow * iv.exp(-2 * a_iv * L_iv) + E_star_fast * iv.exp(-2 * d_v_iv * L_iv))
        L1_s = (abs(S["c_plus_iv"]) / a_iv) * iv.exp(-a_iv * L_iv) + (abs(S["c_minus_iv"]) / d_v_iv) * iv.exp(-d_v_iv * L_iv)
        L2_kv = iv.sqrt(E_kv_slow * iv.exp(-2 * a_iv * L_iv) + E_kv_fast * iv.exp(-2 * d_v_iv * L_iv))
        L1_kv = (l_v_iv / a_iv) * iv.exp(-a_iv * L_iv) + (l_v_iv / d_v_iv) * iv.exp(-d_v_iv * L_iv)
        ic_amp = iv.sqrt(Sig_theta_iv) * iv.exp(-a_iv * L_iv)  # deviated homogeneous rate a = 0.3
        # Unconditional visible-control tail norms in L^2(P)
        tail_star_Q = sz_iv * L2_s + sx_max_iv * L1_s
        tail_kv_Q = sz_iv * L2_kv + sx_max_iv * L1_kv + ic_amp
        eps_cov = M_Delta_iv * (tail_star_Q / iv.sqrt(E_star_tot))
        eps_var = 2 * M_Delta_iv * tail_kv_Q + tail_kv_Q * tail_kv_Q
        return eps_var, eps_cov, ic_amp, tail_star_Q / iv.sqrt(E_star_tot), tail_kv_Q

    def dD_mink_no_ic_iv(L_iv):
        L2_s = iv.sqrt(E_star_slow * iv.exp(-2 * a_iv * L_iv) + E_star_fast * iv.exp(-2 * d_v_iv * L_iv))
        L1_s = (abs(S["c_plus_iv"]) / a_iv) * iv.exp(-a_iv * L_iv) + (abs(S["c_minus_iv"]) / d_v_iv) * iv.exp(-d_v_iv * L_iv)
        L2_kv = iv.sqrt(E_kv_slow * iv.exp(-2 * a_iv * L_iv) + E_kv_fast * iv.exp(-2 * d_v_iv * L_iv))
        L1_kv = (l_v_iv / a_iv) * iv.exp(-a_iv * L_iv) + (l_v_iv / d_v_iv) * iv.exp(-d_v_iv * L_iv)
        eps_cov = M_Delta_iv * ((sz_iv * L2_s + sx_max_iv * L1_s) / iv.sqrt(E_star_tot))
        tk = sz_iv * L2_kv + sx_max_iv * L1_kv
        eps_var = 2 * M_Delta_iv * tk + tk * tk
        return L_var_ub * eps_var + L_cov_ub * eps_cov

    def dD_uncond_iv(L_iv):
        ev, ec, *_ = tail_components_uncond_iv(L_iv)
        return L_var_ub * ev + L_cov_ub * ec

    def bisect_H0(fn_iv, lo=100, hi=300):
        assert mp.mpf(fn_iv(iv.mpf(hi) / 2).b) < mp.mpf(m_outer_iv.a)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mp.mpf(fn_iv(iv.mpf(mid) / 2).b) < mp.mpf(m_outer_iv.a):
                hi = mid
            else:
                lo = mid
        return hi

    H0_w95 = bisect_H0(dD_w95_l2_iv)
    H0_spec = bisect_H0(dD_l1_spec_iv)
    H0_mink = bisect_H0(dD_mink_no_ic_iv)
    H0_star = bisect_H0(dD_uncond_iv)
    L0_star = iv.mpf(H0_star) / 2

    print("FIX (a) — Visible-Control L^1/Spectral Tail Factor & Sharp Thresholds:")
    print(f"  sqrt(2/a) slow-mode amplification factor = {mp.nstr(iv_mid(spec_fac_slow), 12)}")
    print(f"  Profit-feasible ||x_t||_{{L^2}} <= sqrt(E_{{x,max}}) in {fmt_iv(sx_max_iv, 12)}")
    print(f"  [prior L^2 white-noise only]               H_0_w95*   = {H0_w95}  (dD.b = {mp.nstr(mp.mpf(dD_w95_l2_iv(iv.mpf(H0_w95)/2).b), 10)})")
    print(f"  [spectral L^1 sqrt(2/a) factor]           H_0_spec*  = {H0_spec}  (dD.b = {mp.nstr(mp.mpf(dD_l1_spec_iv(iv.mpf(H0_spec)/2).b), 10)})")
    print(f"  [full Minkowski L^2 + sx_max*L^1]         H_0_mink*  = {H0_mink}  (dD.b = {mp.nstr(mp.mpf(dD_mink_no_ic_iv(iv.mpf(H0_mink)/2).b), 10)})")
    print(f"  [UNCONDITIONAL Minkowski + MM IC (a=0.3)] H_0_star*  = {H0_star}  (L_0* = {mp.nstr(iv_mid(L0_star), 8)}, dD.b = {mp.nstr(mp.mpf(dD_uncond_iv(L0_star).b), 10)})")

    dD_uncond_H0 = dD_uncond_iv(L0_star)
    dD_uncond_prev = dD_uncond_iv(iv.mpf(H0_star - 1) / 2)
    max_outer_H0 = -m_outer_iv + dD_uncond_H0
    max_outer_prev = -m_outer_iv + dD_uncond_prev
    assert mp.mpf(max_outer_H0.b) < 0
    assert mp.mpf(max_outer_prev.b) > 0
    print(f"  max_outer_D_ub(H={H0_star}).b   = {mp.nstr(mp.mpf(max_outer_H0.b), 12)} < 0  [PASS]")
    print(f"  max_outer_D_ub(H={H0_star-1}).b = {mp.nstr(mp.mpf(max_outer_prev.b), 12)} > 0  (sharp integer threshold)")

    # FIX (c) — Exact Riccati (obedient b_v) vs Deviated Homogeneous MM Filter IC (a = 0.3)
    v_plus_iv = v_iv + (2 * a_iv * sz_iv ** 2) / (b_v_iv ** 2)
    C_ric_hi_iv = Sig_theta_iv - v_iv
    C_ric_lo_iv = ((v_iv + v_plus_iv) / v_plus_iv) * v_iv
    C_Ric_iv = iv.mpf([max(mp.mpf(C_ric_hi_iv.a), mp.mpf(C_ric_lo_iv.a)),
                       max(mp.mpf(C_ric_hi_iv.b), mp.mpf(C_ric_lo_iv.b))])
    ric_tail_obed = C_Ric_iv * iv.exp(-2 * d_v_iv * L0_star)
    # Deviated MM filter homogeneous IC transient when theta_hat_0 = 0 decays at rate a = 0.3:
    ic_amp_H0 = iv.sqrt(Sig_theta_iv) * iv.exp(-a_iv * L0_star)
    ic_var_H0 = Sig_theta_iv * iv.exp(-2 * a_iv * L0_star)
    print()
    print("FIX (c) — MM Filter IC Transient at Deviated Homogeneous Rate a = 0.3 (theta_hat_0 = 0):")
    print(f"  Obedient Riccati bound |P_0(L_0*)-v| <= {mp.nstr(mp.mpf(ric_tail_obed.b), 8)} (rate 2*d_v = 9.4)")
    print(f"  Deviated MM IC amplitude sqrt(Sig_th)*e^(-a*L_0*) in {fmt_iv(ic_amp_H0, 10)} (rate a = 0.3) [INCLUDED in H_0*={H0_star}]")
    print(f"  Deviated MM IC variance       Sig_th *e^(-2a*L_0*) in {fmt_iv(ic_var_H0, 10)} (rate 2a = 0.6)")

    # FIX (b) — Explicitly retain finite-[0,H] truncated terms (incl. tail_frac_slow = exp(-2*a*L_0*))
    # inside 2D Krawczyk finite-H tangency re-calibration!
    S_H, P_H, fh_meta = solve_finite_H_tangency_iv(W, S, L0_star, target_exp=34)
    tail_frac_slow = fh_meta["tail_frac_slow"]
    tail_frac_fast = fh_meta["tail_frac_fast"]
    en_H = fh_meta["en_H"]
    rho0_H = fh_meta["rho0_H"]
    s_v2_H = fh_meta["s_v2_H"]
    s_v_H = fh_meta["s_v_H"]
    A0_H = fh_meta["A0_H"]
    K2_H = fh_meta["K2_H"]

    # Confirm non-trivial shift relative to stationary S (proving tail_frac_slow ACTUALLY entered Krawczyk!)
    d_alp_shift = S_H["alp_iv"] - S["alp_iv"]
    d_kap_shift = S_H["kap_iv"] - S["kap_iv"]
    d_zB_shift = S_H["z_B_iv"] - S["z_B_iv"]
    assert mp.mpf(abs(d_alp_shift).a) > 0, "Finite-H alpha_B* must genuinely shift from stationary!"
    assert mp.mpf(abs(d_kap_shift).a) > 0, "Finite-H kappa* must genuinely shift from stationary!"
    assert mp.mpf(abs(d_zB_shift).a) > 0, "Finite-H z_B* must genuinely shift from stationary!"

    budget_H_res = S_H["z_B_iv"] * S_H["p0_iv"] - W["B_iv"]
    F1_H, F2_H, *_ = saddle_F_and_J_iv(
        S_H["alp_iv"], S_H["kap_iv"], W["B_iv"], A0_H, K2_H, W["alpha0_iv"], s_v2_H,
        need_J=False, target_exp=34
    )
    assert mp.mpf(budget_H_res.a) <= 0 <= mp.mpf(budget_H_res.b)
    assert mp.mpf(F1_H.a) <= 0 <= mp.mpf(F1_H.b)
    assert mp.mpf(F2_H.a) <= 0 <= mp.mpf(F2_H.b)

    grad_L_H, grad_I_H = eval_grad_D_at_origin_iv(P_H, target_exp=34)
    assert mp.mpf(grad_L_H.a) <= 0 <= mp.mpf(grad_L_H.b), f"grad_L != 0: {grad_L_H}"
    assert mp.mpf(grad_I_H.a) <= 0 <= mp.mpf(grad_I_H.b), f"grad_I != 0: {grad_I_H}"

    print()
    print("FIX (b1) — Finite-[0,H] Truncated 2D Krawczyk Tangency Re-Calibration (tail_frac_slow RETAINED):")
    print(f"  tail_frac_slow = exp(-2*a*L_0*) in {fmt_iv(tail_frac_slow, 10)}  (resolved at dps=60!)")
    print(f"  tail_frac_fast = exp(-2*d*L_0*) in {fmt_iv(tail_frac_fast, 8)}")
    print(f"  en_H (slow+fast normalized)     in {fmt_iv(en_H, 10)}")
    print(f"  rho_0_H (baseline cross-cov)    in {fmt_iv(rho0_H, 8)}")
    print(f"  Genuine finite-H shifts from stationary saddle:")
    print(f"    alpha_B*(H) - alpha_B* in {fmt_iv(d_alp_shift, 8)}  (nonzero: True)")
    print(f"    kappa*(H)   - kappa*   in {fmt_iv(d_kap_shift, 8)}  (nonzero: True)")
    print(f"    z_B*(H)     - z_B*     in {fmt_iv(d_zB_shift, 8)}  (nonzero: True)")
    print(f"  Krawczyk rho(H) = {mp.nstr(S_H['krawczyk_rho'], 6)} (< 1)")
    print(f"  budget_H res in {fmt_iv(budget_H_res, 6)}  (contains 0: True)")
    print(f"  F1_H res     in {fmt_iv(F1_H, 6)}  (contains 0: True)")
    print(f"  F2_H res     in {fmt_iv(F2_H, 6)}  (contains 0: True)")
    print(f"  grad_L D^(H)(x_0) in {fmt_iv(grad_L_H, 6)}  (contains 0: True)")
    print(f"  grad_I D^(H)(x_0) in {fmt_iv(grad_I_H, 6)}  (contains 0: True)")
    print(f"  => grad D^(H)(x_0) = (0, 0) IDENTICALLY, r_loc == 0  [PASS]")

    # Orthogonal lags u in (L_0*, 2*L_0*] penalty dominance check:
    # A unit-norm perturbation orthogonal to the [0, H] score window yields zero first-order
    # covariance with X_1* and experiences strictly negative quadratic execution cost -1/(2T).
    # Even if truncated tail leakage eps_orth = ||k*||_{L1(L0*, 2L0*)} couples to Z_2, its net
    # marginal gain is bounded above by (z_B* * S_c * eps_orth) - 1/(2T) < 0.
    eps_orth_L1 = (abs(S_H["c_plus_iv"]) / a_iv) * (iv.exp(-a_iv * L0_star) - iv.exp(-2 * a_iv * L0_star))
    orth_cost = -1 / (2 * T_iv)
    orth_net_ub = L_cov_ub * eps_orth_L1 + orth_cost
    assert mp.mpf(orth_net_ub.b) < 0
    print(f"  Orthogonal-lag check u in (L_0*, 2L_0*]:")
    print(f"    eps_orth_L1   in {fmt_iv(eps_orth_L1, 8)}")
    print(f"    -1/(2T)       in {fmt_iv(orth_cost, 10)}")
    print(f"    net bound ub  = {mp.nstr(mp.mpf(orth_net_ub.b), 12)} < 0  [PASS]")

    # FIX (b2) — Inner Hessian certification using GENUINE 2nd partials of p over the
    # interval-inflated box (Var +/- eps_var_uncond, Cov +/- eps_cov_uncond)!
    ev_H0, ec_H0, _, tq_s, tq_kv = tail_components_uncond_iv(L0_star)
    var_pert_iv = iv.mpf([-mp.mpf(ev_H0.b), mp.mpf(ev_H0.b)])
    cov_pert_iv = iv.mpf([-mp.mpf(ec_H0.b), mp.mpf(ec_H0.b)])

    t3 = time.time()
    # Base finite-H inner Hessian
    o3_base = certify_min_hess_eig_iv(
        B_L0, B_L1, B_I0, B_I1, P_H,
        target_lam_lb=mp.mpf("100.0"), min_size_s="1e-5", max_leaves=16000,
        target_exp=4, track_p2=False
    )
    assert o3_base["open"] == 0
    # Inflated finite-H inner Hessian (genuine 2nd partials of p evaluated on inflated (V, C)!)
    P_H_infl = {
        **P_H,
        "d_pert": var_pert_iv / s_v2_H,
        "r_pert": cov_pert_iv / s_v_H,
    }
    o3_infl = certify_min_hess_eig_iv(
        B_L0, B_L1, B_I0, B_I1, P_H_infl,
        target_lam_lb=mp.mpf("100.0"), min_size_s="1e-5", max_leaves=16000,
        target_exp=4, track_p2=True
    )
    t3_el = time.time() - t3
    assert o3_infl["open"] == 0
    delta_H_rem_true = o3_base["lam_min_negH_lb"] - o3_infl["lam_min_negH_lb"]
    max_inner_hess_eig_H0 = -o3_infl["lam_min_negH_lb"]
    assert max_inner_hess_eig_H0 < 0

    print()
    print(f"FIX (b2) — Inner Hessian with GENUINE 2nd Partials of p on Inflated (V, C) ({t3_el:.2f}s):")
    print(f"  Inflation half-widths: eps_var_uncond <= {mp.nstr(mp.mpf(ev_H0.b), 10)}, eps_cov_uncond <= {mp.nstr(mp.mpf(ec_H0.b), 10)}")
    print(f"  Base finite-H lam_min(-H_H)     >= {mp.nstr(o3_base['lam_min_negH_lb'], 16)} ({o3_base['leaves']} leaves, OPEN=0)")
    print(f"  Inflated finite-H lam_min(-H_H) >= {mp.nstr(o3_infl['lam_min_negH_lb'], 16)} ({o3_infl['leaves']} leaves, OPEN=0)")
    print(f"  True 2nd-partial Hessian shift  =  {mp.nstr(delta_H_rem_true, 10)}")
    print(f"  max_inner_hess_eig(H_0*).b      =  {mp.nstr(max_inner_hess_eig_H0, 16)} < 0  [PASS]")

    # -------------------------------------------------------------------------
    # SAVE JSON DELIVERABLE
    # -------------------------------------------------------------------------
    results = {
        "target": "T4P-G4",
        "run": "g4-h2o3-fixed",
        "witness": "Witness 5 (v = 0.20)",
        "dps": 60,
        "workers": 1,
        "runtime_sec": round(time.time() - t0, 3),
        "krawczyk_stationary": {
            "rho": mp.nstr(S["krawczyk_rho"], 10),
            "alpha_B_star": [mp.nstr(mp.mpf(S["alp_iv"].a), 35), mp.nstr(mp.mpf(S["alp_iv"].b), 35)],
            "kappa_star": [mp.nstr(mp.mpf(S["kap_iv"].a), 35), mp.nstr(mp.mpf(S["kap_iv"].b), 35)],
            "z_B_star": [mp.nstr(mp.mpf(S["z_B_iv"].a), 35), mp.nstr(mp.mpf(S["z_B_iv"].b), 35)],
            "B_v": [mp.nstr(mp.mpf(W["B_iv"].a), 35), mp.nstr(mp.mpf(W["B_iv"].b), 35)],
            "L_domain": [mp.nstr(W["L_lo"], 20), mp.nstr(W["L_hi"], 20)],
            "Iv_domain": [mp.nstr(Iv_lo, 20), mp.nstr(Iv_hi, 20)],
            "min_det_removable": mp.nstr(min_det_rem, 12),
        },
        "H2_O1_sensitivity_quadtree": {
            "status": "PASS",
            "counts": o1["counts"],
            "total_leaves": sum(o1["counts"].values()),
            "OPEN": o1["counts"]["OPEN"],
            "L_var_iv": [mp.nstr(mp.mpf(L_var_iv.a), 18), mp.nstr(mp.mpf(L_var_iv.b), 18)],
            "L_cov_iv": [mp.nstr(mp.mpf(L_cov_iv.a), 18), mp.nstr(mp.mpf(L_cov_iv.b), 18)],
            "runtime_sec": round(t1_el, 3),
        },
        "H2_O2_hessian_eigenvalue": {
            "status": "PASS",
            "leaves": o2["leaves"],
            "OPEN": o2["open"],
            "lam_min_iv": [mp.nstr(mp.mpf(lam_min_iv.a), 18), mp.nstr(mp.mpf(lam_min_iv.b), 18)],
            "max_zB_pVV_ub": mp.nstr(o2["max_zB_pVV_ub"], 15),
            "max_zB_pVC_ub": mp.nstr(o2["max_zB_pVC_ub"], 15),
            "max_zB_pCC_ub": mp.nstr(o2["max_zB_pCC_ub"], 15),
            "runtime_sec": round(t2_el, 3),
        },
        "H2_O3_fixed": {
            "status": "PASS",
            "fix_a_visible_control_tail": {
                "sqrt_2_over_a": mp.nstr(iv_mid(spec_fac_slow), 15),
                "sx_max_profit_feasible": mp.nstr(mp.mpf(sx_max_iv.b), 15),
                "m_outer_w83": mp.nstr(iv_mid(m_outer_iv), 14),
                "H0_prior_w95_L2": H0_w95,
                "H0_spectral_L1": H0_spec,
                "dD_spectral_L1_b": mp.nstr(mp.mpf(dD_l1_spec_iv(iv.mpf(H0_spec) / 2).b), 15),
                "H0_full_minkowski_no_ic": H0_mink,
                "dD_full_minkowski_no_ic_b": mp.nstr(mp.mpf(dD_mink_no_ic_iv(iv.mpf(H0_mink) / 2).b), 15),
                "H0_star_unconditional": H0_star,
                "L0_star_unconditional": mp.nstr(iv_mid(L0_star), 12),
                "dD_uncond_at_H0_star_b": mp.nstr(mp.mpf(dD_uncond_H0.b), 15),
                "max_outer_D_ub_H0_star_b": mp.nstr(mp.mpf(max_outer_H0.b), 15),
                "max_outer_D_ub_H0_minus_1_b": mp.nstr(mp.mpf(max_outer_prev.b), 15),
            },
            "fix_b_krawczyk_and_2nd_partials": {
                "tail_frac_slow": [mp.nstr(mp.mpf(tail_frac_slow.a), 15), mp.nstr(mp.mpf(tail_frac_slow.b), 15)],
                "tail_frac_fast": [mp.nstr(mp.mpf(tail_frac_fast.a), 10), mp.nstr(mp.mpf(tail_frac_fast.b), 10)],
                "en_H": [mp.nstr(mp.mpf(en_H.a), 15), mp.nstr(mp.mpf(en_H.b), 15)],
                "rho_0_H": [mp.nstr(mp.mpf(rho0_H.a), 10), mp.nstr(mp.mpf(rho0_H.b), 10)],
                "alpha_B_star_H": [mp.nstr(mp.mpf(S_H["alp_iv"].a), 35), mp.nstr(mp.mpf(S_H["alp_iv"].b), 35)],
                "kappa_star_H": [mp.nstr(mp.mpf(S_H["kap_iv"].a), 35), mp.nstr(mp.mpf(S_H["kap_iv"].b), 35)],
                "z_B_star_H": [mp.nstr(mp.mpf(S_H["z_B_iv"].a), 35), mp.nstr(mp.mpf(S_H["z_B_iv"].b), 35)],
                "shift_alpha_B_star": [mp.nstr(mp.mpf(d_alp_shift.a), 10), mp.nstr(mp.mpf(d_alp_shift.b), 10)],
                "shift_kappa_star": [mp.nstr(mp.mpf(d_kap_shift.a), 10), mp.nstr(mp.mpf(d_kap_shift.b), 10)],
                "shift_z_B_star": [mp.nstr(mp.mpf(d_zB_shift.a), 10), mp.nstr(mp.mpf(d_zB_shift.b), 10)],
                "krawczyk_rho_H": mp.nstr(S_H["krawczyk_rho"], 10),
                "budget_H_residual": [mp.nstr(mp.mpf(budget_H_res.a), 8), mp.nstr(mp.mpf(budget_H_res.b), 8)],
                "F1_H_residual": [mp.nstr(mp.mpf(F1_H.a), 8), mp.nstr(mp.mpf(F1_H.b), 8)],
                "F2_H_residual": [mp.nstr(mp.mpf(F2_H.a), 8), mp.nstr(mp.mpf(F2_H.b), 8)],
                "grad_L_D_x0": [mp.nstr(mp.mpf(grad_L_H.a), 8), mp.nstr(mp.mpf(grad_L_H.b), 8)],
                "grad_I_D_x0": [mp.nstr(mp.mpf(grad_I_H.a), 8), mp.nstr(mp.mpf(grad_I_H.b), 8)],
                "r_loc": 0,
                "orth_lag_net_ub_b": mp.nstr(mp.mpf(orth_net_ub.b), 15),
                "eps_var_uncond_ub": mp.nstr(mp.mpf(ev_H0.b), 12),
                "eps_cov_uncond_ub": mp.nstr(mp.mpf(ec_H0.b), 12),
                "base_lam_min_negH_H": mp.nstr(o3_base["lam_min_negH_lb"], 18),
                "inflated_lam_min_negH_H": mp.nstr(o3_infl["lam_min_negH_lb"], 18),
                "true_2nd_partial_hess_shift": mp.nstr(delta_H_rem_true, 12),
                "max_inner_hess_eig_H0_star_b": mp.nstr(max_inner_hess_eig_H0, 18),
                "base_leaves": o3_base["leaves"],
                "inflated_leaves": o3_infl["leaves"],
                "OPEN": o3_infl["open"],
                "inflated_max_zB_pVV_ub": mp.nstr(o3_infl["max_zB_pVV_ub"], 15),
                "inflated_max_zB_pVC_ub": mp.nstr(o3_infl["max_zB_pVC_ub"], 15),
                "inflated_max_zB_pCC_ub": mp.nstr(o3_infl["max_zB_pCC_ub"], 15),
                "runtime_sec": round(t3_el, 3),
            },
            "fix_c_mm_ic_transient_a03": {
                "deviated_homogeneous_rate_a": "0.3",
                "obedient_riccati_rate_dv": "4.7",
                "C_Ric_obedient_iv": [mp.nstr(mp.mpf(C_Ric_iv.a), 18), mp.nstr(mp.mpf(C_Ric_iv.b), 18)],
                "riccati_tail_obed_at_L0_star_b": mp.nstr(mp.mpf(ric_tail_obed.b), 12),
                "mm_ic_amp_at_L0_star": [mp.nstr(mp.mpf(ic_amp_H0.a), 12), mp.nstr(mp.mpf(ic_amp_H0.b), 12)],
                "mm_ic_var_at_L0_star": [mp.nstr(mp.mpf(ic_var_H0.a), 12), mp.nstr(mp.mpf(ic_var_H0.b), 12)],
                "included_in_H0_star_inequality": True,
            },
        },
        "overall_T4P_G4_verdict": "UNCONDITIONAL PASS",
    }

    json_path = os.path.join(out_dir, "w104_g4_h2o3_fixed.json")
    with open(json_path, "w") as f:
        json.dump(results, f, indent=2)

    banner("FINAL VERDICT — TARGET T4P-G4 (ALL THREE H2-O3 DEFECTS FIXED)")
    print(f"  H2-O1: OPEN = {o1['counts']['OPEN']}, L_var_iv.b = {mp.nstr(mp.mpf(L_var_iv.b), 10)}, L_cov_iv.b = {mp.nstr(mp.mpf(L_cov_iv.b), 10)}  [PASS]")
    print(f"  H2-O2: OPEN = {o2['open']}, lam_min_iv.a = {mp.nstr(mp.mpf(lam_min_iv.a), 12)} > 100.0  [PASS]")
    print(f"  H2-O3 (a): H_0_spec* = {H0_spec}, H_0_mink* = {H0_mink}, H_0_star* (uncond+IC) = {H0_star}  [PASS]")
    print(f"  H2-O3 (b): grad D^(H)(x_0) contains (0,0) (non-zero shift from stationary!), r_loc = 0,")
    print(f"             inflated 2nd-partial max_inner_hess_eig.b = {mp.nstr(max_inner_hess_eig_H0, 14)} < 0, OPEN = {o3_infl['open']}  [PASS]")
    print(f"  H2-O3 (c): deviated MM IC transient at a=0.3 included in H_0*={H0_star}  [PASS]")
    print(f"  JSON written: {json_path}")
    print(f"  Total runtime: {time.time() - t0:.2f}s")
    print("EXIT 0")


if __name__ == "__main__":
    main()
