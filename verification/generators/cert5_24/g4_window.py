#!/usr/bin/env python3
"""
g4_window.py: common part of the two programs for Certificate 8.24 (v = 0.20).

The sanction uses the order flow within distance x = H/2 of the audit date only.
Calibration for the window (E1 = e^{-2ax}, E2 = e^{-2dx}, G_L = dG/dL at the recommended strategy):
    A0_H = A0 (1 - E1),  K_H = K / (1 - E2),  alpha0_H = alpha0 (1 - E1),
    s_H^2 = s^2 + l^2 E1/(2a) + l^2 E2/(2d),
    c_+ = 1/G_L,  c_- = -2 l K_H (alpha - alpha0_H),
    beta^2 = A0_H + K_H (alpha - alpha0_H)^2 = c_+^2 (1-E1)/(2a) + c_-^2 (1-E2)/(2d)   (no cross term).
E1 and E2 may be intervals [0, e^{-a H0}], [0, e^{-d H0}]: the result then holds for every H >= H0.

Routines marked verbatim are those of repro_g3_tile_sample.py and verify_g4_h2o3_fixed.py, except
that the error bound of eval_I_basis_iv has an outward factor 1 + 1e-20 and iv_sq rounds outward.
"""
import sys
sys.dont_write_bytecode = True
if not __debug__:
    sys.exit("python -O removes the assert checks of this program: run it without -O")
import mpmath as mp

iv = mp.iv
mp.mp.dps = 40
iv.dps = 40

def certify_iv_root(fn_mp, fn_iv, seed_str, half_width_str="1e-65"):
    root = mp.findroot(fn_mp, mp.mpf(seed_str))
    for hw_str in (half_width_str, "1e-55", "1e-40"):
        hw = mp.mpf(hw_str)
        lo, hi = root - hw, root + hw
        flo, fhi = fn_iv(iv.mpf(lo)), fn_iv(iv.mpf(hi))
        if (flo.b < 0 and fhi.a > 0) or (flo.a > 0 and fhi.b < 0):
            return iv.mpf([lo, hi])
    raise AssertionError(f"IVT root bracket failed near {seed_str}")

def eval_I_basis_iv(r1, r2, rhs, ms=(0, 1, 2), ns=(0, 1, 2), a_strip_str="0.6", target_exp=72):
    """
    Rigorous outward-rounded mpmath.iv enclosure of:
      I_{m,n}(r1, r2, rhs) = (1/pi) int_{-infty}^{infty}
          exp(-c (1+u^2)) / ((1+u^2)^m (r1 + r2(1+u^2))^{n+1/2}) du
    where c = rhs / (2 r1) > 0, r1 > 0, r2 > 0.
    Exact Cauchy-strip aliasing bound + real-axis truncation tail bound.
    """
    assert r1.a > 0 and r2.a > 0 and rhs.a > 0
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
            elif m == -2:
                s_pows[m] = s * s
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

            tot_err = (alias_err + tail_err) * (1 + mp.mpf('1e-20'))
            res[(m, n)] = two_h_pi * sums[(m, n)] + iv.mpf([-tot_err, tot_err])
    return res

def eval_p_es_monotone_iv(r1, r2, rhs, target_exp=36):
    """
    Exact ZERO-WRAPPING monotone-corner enclosure of p(r1, r2, rhs) and E_S(r1, r2, rhs).
    In the theta-integral representation:
      p   = (2/pi) int_0^{atan(sqrt(r1/r2))} exp(-rhs/(2a)) dtheta
      E_S = (2/pi) int_0^{atan(sqrt(r1/r2))} a * exp(-rhs/(2a)) dtheta,   a = r1 cos^2 th - r2 sin^2 th > 0.
    Both integrands and the upper limit are strictly increasing in r1, strictly decreasing
    in r2, and strictly decreasing in rhs (since d/da [a e^{-rhs/(2a)}] = (1 + rhs/(2a)) e^{-rhs/(2a)} > 0).
    """
    I_lo = eval_I_basis_iv(iv.mpf(r1.a), iv.mpf(r2.b), iv.mpf(rhs.b), ms=(1, 2), ns=(0,), target_exp=target_exp)
    I_hi = eval_I_basis_iv(iv.mpf(r1.b), iv.mpf(r2.a), iv.mpf(rhs.a), ms=(1, 2), ns=(0,), target_exp=target_exp)
    sr1_a = iv.sqrt(iv.mpf(r1.a))
    sr1_b = iv.sqrt(iv.mpf(r1.b))
    p_lo = sr1_a * I_lo[(1, 0)]
    p_hi = sr1_b * I_hi[(1, 0)]
    es_lo = (iv.mpf(r1.a) * sr1_a) * I_lo[(2, 0)]
    es_hi = (iv.mpf(r1.b) * sr1_b) * I_hi[(2, 0)]
    return iv.mpf([p_lo.a, p_hi.b]), iv.mpf([es_lo.a, es_hi.b])

def eval_p_es_derivs_iv(r1, r2, rhs, need_hess=True, target_exp=72):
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

def eval_p_hess_q1q2_iv(r1, r2, rhs, target_exp=20):
    """
    Exact second partials of p(r1, r2, rhs) wrt (r1, r2) via the Cauchy-strip
    I_{m,n} basis (exponentially convergent, no O(1/N^2) endpoint padding!).

    p = r1^{1/2} I_{1,0}
    dI_{m,n}/dr1 = (c/r1) I_{m-1,n} - (n+1/2) I_{m,n+1},   c = rhs/(2 r1)
    dI_{m,n}/dr2 = -(n+1/2) I_{m-1,n+1}
    """
    I = eval_I_basis_iv(r1, r2, rhs, ms=(-2, -1, 0, 1), ns=(0, 1, 2), target_exp=target_exp)
    c = rhs / (2 * r1)
    cr1 = c / r1
    sr1 = iv.sqrt(r1)
    ir1 = 1 / sr1

    # First partials of I_{1,0}, I_{0,0}, I_{1,1}, I_{0,1} wrt r1 and r2
    dI10_1 = cr1 * I[(0, 0)] - iv.mpf("0.5") * I[(1, 1)]
    dI00_1 = cr1 * I[(-1, 0)] - iv.mpf("0.5") * I[(0, 1)]
    dI11_1 = cr1 * I[(0, 1)] - iv.mpf("1.5") * I[(1, 2)]
    dI01_1 = cr1 * I[(-1, 1)] - iv.mpf("1.5") * I[(0, 2)]

    dI10_2 = -iv.mpf("0.5") * I[(0, 1)]
    dI01_2 = -iv.mpf("1.5") * I[(-1, 2)]

    # p_r1 = (1/2) r1^{-1/2} I_{1,0} + c r1^{-1/2} I_{0,0} - (1/2) r1^{1/2} I_{1,1}
    #      = (1/2) r1^{-1/2} I_{1,0} + (rhs/2) r1^{-3/2} I_{0,0} - (1/2) r1^{1/2} I_{1,1}
    p_r1 = (ir1 / 2) * I[(1, 0)] + c * ir1 * I[(0, 0)] - (sr1 / 2) * I[(1, 1)]
    p_r2 = -(sr1 / 2) * I[(0, 1)]

    # Second partials
    # d/dr1 [ (1/2) r1^{-1/2} I_{1,0} ] = -(1/4) r1^{-3/2} I_{1,0} + (1/2) r1^{-1/2} dI10_1
    # d/dr1 [ (rhs/2) r1^{-3/2} I_{0,0} ] = -(3/2) c r1^{-3/2} I_{0,0} + c r1^{-1/2} dI00_1
    # d/dr1 [ -(1/2) r1^{1/2} I_{1,1} ] = -(1/4) r1^{-1/2} I_{1,1} - (1/2) r1^{1/2} dI11_1
    r1_m32 = ir1 / r1
    p_r1r1 = (
        -iv.mpf("0.25") * r1_m32 * I[(1, 0)] + iv.mpf("0.5") * ir1 * dI10_1
        - iv.mpf("1.5") * c * r1_m32 * I[(0, 0)] + c * ir1 * dI00_1
        - iv.mpf("0.25") * ir1 * I[(1, 1)] - iv.mpf("0.5") * sr1 * dI11_1
    )
    # p_r1r2 = d/dr1 [ -(1/2) r1^{1/2} I_{0,1} ] = -(1/4) r1^{-1/2} I_{0,1} - (1/2) r1^{1/2} dI01_1
    p_r1r2 = -iv.mpf("0.25") * ir1 * I[(0, 1)] - iv.mpf("0.5") * sr1 * dI01_1
    # p_r2r2 = d/dr2 [ -(1/2) r1^{1/2} I_{0,1} ] = -(1/2) r1^{1/2} dI01_2 = (3/4) r1^{1/2} I_{-1,2}
    p_r2r2 = -(sr1 / 2) * dI01_2
    return p_r1, p_r2, p_r1r1, p_r1r2, p_r2r2

def setup_globals():
    a_iv, Sig_iv, sz_iv = iv.mpf("0.3"), iv.mpf("1.0"), iv.mpf("1.0")
    k_iv, f_iv, tau_iv = iv.mpf("0.05"), iv.mpf("0.20"), iv.mpf("0.10")
    a_mp, Sig_mp, k_mp, f_mp = mp.mpf("0.3"), mp.mpf("1.0"), mp.mpf("0.05"), mp.mpf("0.20")

    def l_mp(u): return mp.sqrt(Sig_mp - 2 * a_mp * u)
    def l_iv(u): return iv.sqrt(Sig_iv - 2 * a_iv * u)

    v0_iv = certify_iv_root(
        lambda u: l_mp(u) * (1 - mp.sqrt(2 * k_mp / u)) - f_mp,
        lambda u: l_iv(u) * (1 - iv.sqrt(2 * k_iv / u)) - f_iv,
        "0.16"
    )
    T_iv = l_iv(v0_iv) / iv.sqrt(2 * k_iv * v0_iv)
    # Note: J_0(v) - B(v) == k*T + f is EXACTLY independent of v!
    thresh_iv = k_iv * T_iv + f_iv

    # Step 3A global L0 interval [L_lo, L_hi] (independent of v!)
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
    assert L_lo_seed is not None and L_hi_seed is not None
    L_lo_iv = certify_iv_root(g1d_mp, g1d_iv, L_lo_seed, "1e-45")
    L_hi_iv = certify_iv_root(g1d_mp, g1d_iv, L_hi_seed, "1e-45")
    assert g1d_iv(iv.mpf(L_lo_iv.a)).b < 0
    assert g1d_iv(iv.mpf(L_hi_iv.b)).b < 0

    return {
        "a_iv": a_iv, "Sig_iv": Sig_iv, "sz_iv": sz_iv,
        "k_iv": k_iv, "f_iv": f_iv, "tau_iv": tau_iv,
        "v0_iv": v0_iv, "T_iv": T_iv, "thresh_iv": thresh_iv,
        "L_lo": mp.mpf(L_lo_iv.a), "L_hi": mp.mpf(L_hi_iv.b),
    }

def derived_params_iv(v_iv, G):
    a_iv, Sig_iv, sz_iv = G["a_iv"], G["Sig_iv"], G["sz_iv"]
    k_iv, f_iv, tau_iv, T_iv = G["k_iv"], G["f_iv"], G["tau_iv"], G["T_iv"]
    l_v_iv = iv.sqrt(Sig_iv - 2 * a_iv * v_iv)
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
        "v_iv": v_iv, "l_v_iv": l_v_iv, "b_v_iv": b_v_iv, "d_v_iv": d_v_iv,
        "I_v0_iv": I_v0_iv, "J_0_iv": J_0_iv, "B_iv": B_iv,
        "s_v2_iv": s_v2_iv, "s_v_iv": s_v_iv,
        "c_g_iv": c_g_iv, "ell0_iv": ell0_iv, "A0_iv": A0_iv, "K2_iv": K2_iv,
        "alpha0_iv": alpha0_iv,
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

def saddle_F_and_J_iv(alp, kap, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True, target_exp=36):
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

def enclose_Iv_bounds_iv(L_lo_mp, L_hi_mp, a_iv, d_v_iv, M=128):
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

def iv_mid(x):
    return (mp.mpf(x.a) + mp.mpf(x.b)) / 2 if isinstance(x, iv.mpf) else mp.mpf(x)

def iv_width(x):
    return mp.mpf(x.b) - mp.mpf(x.a)

def iv_sq(x):
    p = iv.mpf(x.a) * iv.mpf(x.a)
    q = iv.mpf(x.b) * iv.mpf(x.b)
    if x.a >= 0:
        return iv.mpf([p.a, q.b])
    if x.b <= 0:
        return iv.mpf([q.a, p.b])
    return iv.mpf([0, max(p.b, q.b)])

def eval_hess_D_ub_centered_iv(L0_box, Iv_box, P, target_exp=8):
    a_iv, d_v_iv, l_v_iv, I_v0_iv = P["a_iv"], P["d_v_iv"], P["l_v_iv"], P["I_v0_iv"]
    T_iv, rhs_iv, z_B_iv = P["T_iv"], P["rhs_iv"], P["z_B_iv"]
    c_r1, c_r2, c_d1, c_d2 = P["c_r1"], P["c_r2"], P["c_d1"], P["c_d2"]
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]

    P11 = (1 - iv_sq(L0_box)) / (2 * a_iv)
    P12 = (P11 - L0_box * Iv_box) / (a_iv + d_v_iv)
    P22 = (2 * P12 - iv_sq(Iv_box)) / (2 * d_v_iv)
    detP = P11 * P22 - iv_sq(P12)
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
    r_off = c_r1 * dL_b + c_r2 * dI_b
    d_diag = 1 + c_d1 * dL_b + c_d2 * dI_b
    tr = kb * r_off + ka * d_diag
    tr_L = kb * c_r1 + ka * c_d1
    tr_I = kb * c_r2 + ka * c_d2
    ds = d_diag - iv_sq(r_off)
    ds_L = c_d1 - 2 * r_off * c_r1
    ds_I = c_d2 - 2 * r_off * c_r2
    ds_LL = -2 * c_r1**2
    ds_LI = -2 * c_r1 * c_r2
    ds_II = -2 * c_r2**2
    detQ = -kb2 * ds
    detQ_L, detQ_I = -kb2 * ds_L, -kb2 * ds_I
    detQ_LL, detQ_LI, detQ_II = -kb2 * ds_LL, -kb2 * ds_LI, -kb2 * ds_II

    U = iv_sq(tr) - 4 * detQ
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

    q1_dir = (tr + sqU) / 2
    q2_dir = (sqU - tr) / 2
    q1_L, q1_I = (tr_L + sqU_L) / 2, (tr_I + sqU_I) / 2
    q2_L, q2_I = (sqU_L - tr_L) / 2, (sqU_I - tr_I) / 2
    q1_LL, q1_LI, q1_II = sqU_LL / 2, sqU_LI / 2, sqU_II / 2
    q2_LL, q2_LI, q2_II = sqU_LL / 2, sqU_LI / 2, sqU_II / 2

    # Centered mean-value form for (q_1, q_2) around box midpoint (L_m, I_m)
    L_m = iv.mpf(iv_mid(L0_box))
    I_m = iv.mpf(iv_mid(Iv_box))
    dL_m = L_m - l_v_iv
    dI_m = I_m - I_v0_iv
    r_m = c_r1 * dL_m + c_r2 * dI_m
    dd_m = 1 + c_d1 * dL_m + c_d2 * dI_m
    tr_m = kb * r_m + ka * dd_m
    ds_m = dd_m - iv_sq(r_m)
    U_m = iv_sq(tr_m) - 4 * (-kb2 * ds_m)
    if U_m.a > 0:
        sqU_m = iv.sqrt(U_m)
        q1_m = (tr_m + sqU_m) / 2
        q2_m = (sqU_m - tr_m) / 2
        q1_mv = q1_m + q1_L * (L0_box - L_m) + q1_I * (Iv_box - I_m)
        q2_mv = q2_m + q2_L * (L0_box - L_m) + q2_I * (Iv_box - I_m)
        q1 = iv.mpf([max(q1_dir.a, q1_mv.a), min(q1_dir.b, q1_mv.b)])
        q2 = iv.mpf([max(q2_dir.a, q2_mv.a), min(q2_dir.b, q2_mv.b)])
    else:
        q1, q2 = q1_dir, q2_dir

    if not (q1.a > 0 and q2.a > 0):
        return None

    p1, p2, p11, p12, p22 = eval_p_hess_q1q2_iv(q1, q2, rhs_iv, target_exp=target_exp)

    p_LL = p1 * q1_LL + p2 * q2_LL + p11 * q1_L * q1_L + 2 * p12 * q1_L * q2_L + p22 * q2_L * q2_L
    p_LI = p1 * q1_LI + p2 * q2_LI + p11 * q1_L * q1_I + p12 * (q1_L * q2_I + q1_I * q2_L) + p22 * q2_L * q2_I
    p_II = p1 * q1_II + p2 * q2_II + p11 * q1_I * q1_I + 2 * p12 * q1_I * q2_I + p22 * q2_I * q2_I

    return G_LL - z_B_iv * p_LL, G_LI - z_B_iv * p_LI, G_II - z_B_iv * p_II

def eval_p_only_derivs_iv(r1, r2, rhs, target_exp=6):
    I = eval_I_basis_iv(r1, r2, rhs, ms=(0, 1), ns=(0, 1), target_exp=target_exp)
    c = rhs / (2 * r1)
    sr1 = iv.sqrt(r1)
    ir1 = 1 / sr1
    p = sr1 * I[(1, 0)]
    p_r1 = (ir1 / 2) * I[(1, 0)] + c * ir1 * I[(0, 0)] - (sr1 / 2) * I[(1, 1)]
    p_r2 = -(sr1 / 2) * I[(0, 1)]
    p_rhs = -(ir1 / 2) * I[(0, 0)]
    return p, p_r1, p_r2, p_rhs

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


# ---------------------------------------------------------------- window calibration
def hi(x):
    return mp.mpf(x.b)


def lo(x):
    return mp.mpf(x.a)


def window_setup(H, uniform):
    """Window parameters for the horizon H, or for all horizons >= H if uniform."""
    mp.mp.dps = iv.dps = 80          # globals; later operations round outward at 40 digits
    G = setup_globals()
    mp.mp.dps = iv.dps = 40
    pv = derived_params_iv(iv.mpf("0.20"), G)
    a, d, l, T = G["a_iv"], pv["d_v_iv"], pv["l_v_iv"], G["T_iv"]
    E1, E2 = iv.exp(-a * H), iv.exp(-d * H)
    if uniform:
        E1, E2 = iv.mpf([0, E1.b]), iv.mpf([0, E2.b])
    s2 = pv["s_v2_iv"] + l * l * E1 / (2 * a) + l * l * E2 / (2 * d)
    A0, K, al0 = pv["A0_iv"] * (1 - E1), pv["K2_iv"] / (1 - E2), pv["alpha0_iv"] * (1 - E1)
    S = certify_saddle_krawczyk(pv["B_iv"], A0, K, al0, s2,
                                alp_seed="0.12102310576334317423", kap_seed="11.016490932269799017",
                                a_iv=a, d_v_iv=d, l_v_iv=l, ell0_iv=pv["ell0_iv"], target_exp=26)
    al, be, s = S["alp_iv"], S["bet_iv"], iv.sqrt(s2)
    GL = 1 - l / (2 * a * T * pv["v_iv"] ** 2)
    cp, cm = 1 / GL, -2 * l * K * (al - al0)
    # |I' - I| <= e^{-dx} (sqrt(1/(2a)) + l/sqrt(2d))/sqrt(2d)
    eta = (iv.exp(-d * H / 2) * (iv.sqrt(1 / (2 * a)) + l / iv.sqrt(2 * d)) / iv.sqrt(2 * d)).b
    P = {
        "a_iv": a, "d_v_iv": d, "l_v_iv": l, "I_v0_iv": pv["I_v0_iv"], "J_0_iv": pv["J_0_iv"],
        "B_iv": pv["B_iv"], "T_iv": T, "th_iv": G["thresh_iv"], "v_iv": pv["v_iv"],
        "rhs_iv": S["rhs_iv"], "p0_iv": S["p0_iv"], "z_B_iv": S["z_B_iv"],
        "c_r1": cp * (1 - E1) / (2 * a * be * s), "c_r2": cm / (be * s),
        "c_d1": -l * (1 - E1) / (a * s2), "c_d2": -2 * l / s2,
        "kb": 2 * be / s, "ka": al / s2, "kb2": be * be / s2,
        "eta": iv.mpf([-mp.mpf(eta), mp.mpf(eta)]), "G_L": GL,
    }
    norm = cp ** 2 * (1 - E1) / (2 * a) + cm ** 2 * (1 - E2) / (2 * d) - be * be
    assert lo(norm) <= 0 <= hi(norm)
    I_lo, I_hi, _ = enclose_Iv_bounds_iv(G["L_lo"], G["L_hi"], a, d, M=256)
    pad = mp.mpf("1e-35")
    P["range"] = (G["L_lo"] - pad, G["L_hi"] + pad, I_lo - pad, I_hi + pad)
    return P, S, dict(A0=A0, K=K, al0=al0, s2=s2)


def payoff(L, I, P):
    """P11, P22, det P, E of the proposition on G."""
    a, d = P["a_iv"], P["d_v_iv"]
    P11 = (1 - iv_sq(L)) / (2 * a)
    P12 = (P11 - L * I) / (a + d)
    P22 = (2 * P12 - iv_sq(I)) / (2 * d)
    det = P11 * P22 - iv_sq(P12)
    return P11, P12, P22, det


def G_grad(L, I, P11, P12, P22, det, P):
    a, d, T = P["a_iv"], P["d_v_iv"], P["T_iv"]
    c1, c2 = (P22 * L - P12 * I) / det, (P11 * I - P12 * L) / det
    p11L = -L / a
    p12L = (p11L - I) / (a + d)
    p22L = p12L / d
    p12I = -L / (a + d)
    p22I = (p12I - I) / d
    gL = 1 - (2 * c1 - (p11L * iv_sq(c1) + 2 * p12L * c1 * c2 + p22L * iv_sq(c2))) / (2 * T)
    gI = -(2 * c2 - (2 * p12I * c1 * c2 + p22I * iv_sq(c2))) / (2 * T)
    return gL, gI


def spectrum(L, I, P):
    """q1, q2 and the data for their gradient; I is already the window parameter I'."""
    dL, dI = L - P["l_v_iv"], I - P["I_v0_iv"]
    r = P["c_r1"] * dL + P["c_r2"] * dI
    dd = 1 + P["c_d1"] * dL + P["c_d2"] * dI
    ds = dd - iv_sq(r)
    if not (dd.a > 0 and ds.a > 0):
        return dd, ds, None
    t = P["kb"] * r + P["ka"] * dd
    U = iv_sq(t) + 4 * P["kb2"] * ds
    sq = iv.sqrt(U)
    q1, q2 = (sq + t) / 2, (sq - t) / 2
    if not (q1.a > 0 and q2.a > 0):
        return dd, ds, None
    return dd, ds, (r, t, sq, q1, q2)
