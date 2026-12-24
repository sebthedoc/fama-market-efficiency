#!/usr/bin/env python3
"""
repro_g4_m_outer.py: regenerate the stationary outer margin m_outer at v = 0.20,
the one input of repro_g4_h159_h160.py that is otherwise a recorded constant
(7.503043057e-9).

Standalone: Python 3 and mpmath only. No record is read.

What is computed
----------------
At v = 0.20 (a = 0.3, Sigma = sigma_z = 1, k = 0.05, f = 0.20, tau = 0.10):
 1. the stationary saddle (alpha*, kappa*) by a 2D Krawczyk step at 80 digits;
 2. the admissible rectangle [L_lo, L_hi] x [I_lo, I_hi];
 3. negative definiteness of the Hessian of D_ub on the box of radius
    r0 = 0.001 around (l_v, I_v0) (the inner region);
 4. on the complement (the outer region), split into 32 strips, an adaptive
    quadtree down to side 2e-5 that classifies each leaf as infeasible, profit
    below B, or D_ub.b < 0, where
        D_ub = G(L, I) - z_B (p(q1, q2, rhs) - p0)
    and p is enclosed by a midpoint rule with a second-derivative remainder.
    m_outer = - max over those leaves of D_ub.b.

The printed margin is a property of this enclosure procedure (strip layout,
leaf size, quadrature orders), not the exact supremum: a different certified
procedure would give a different valid m_outer.

Routines are copied verbatim from the original generator.

Usage
-----
  python3 -B repro_g4_m_outer.py --workers 12     # about 40 CPU-minutes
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
from concurrent.futures import ProcessPoolExecutor
import mpmath as mp

mp.mp.dps = 80
mp.iv.dps = 80
iv = mp.iv


# =============================================================================
# Stationary certificate at one v (Krawczyk saddle, Hessian box, complement strips)
# verbatim from verify_krawczyk_2d.py
# =============================================================================

def banner(title: str) -> None:
    print()
    print("=" * 92)
    print(title)
    print("=" * 92)

def fnum(x, n=18):
    return mp.nstr(mp.mpf(x.a) if isinstance(x, iv.mpf) else mp.mpf(x), n)

def fmt_iv(x, n=18):
    return f"[{mp.nstr(mp.mpf(x.a), n)}, {mp.nstr(mp.mpf(x.b), n)}]"

def iv_mid(x):
    return (mp.mpf(x.a) + mp.mpf(x.b)) / 2 if isinstance(x, iv.mpf) else mp.mpf(x)

def iv_width(x):
    return mp.mpf(x.b) - mp.mpf(x.a)

def certify_iv_root(fn_mp, fn_iv, seed_str, half_width_str="1e-65"):
    """Find root in mpmath (dps=80) and certify enclosure in mpmath.iv via IVT."""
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
    Rigorous outward-rounded mpmath.iv enclosure of the Gaussian-integral basis:
      I_{m,n}(r1, r2, rhs) = (1/pi) int_{-infty}^{infty} e^{-c (1+u^2)} / ((1+u^2)^m (r1 + r2(1+u^2))^{n+1/2}) du
    where c = rhs / (2 r1) > 0, r1 > 0, r2 > 0.

    Error bound is 100% rigorous (zero heuristic padding):
      1. Truncation tail |u| > U bounded analytically via int_U^infty e^{-c u^2} du <= e^{-c U^2}/(2 c U).
      2. Trapezoidal discretization error bounded via Cauchy's theorem on the strip |Im(u)| <= a < 1
         (strictly inside the nearest singularities u = +-i and +-i sqrt(1 + r1/r2)):
           |h sum_{k in Z} f(kh) - int_R f(u) du| <= 2 M(a) / (e^{2 pi a / h} - 1).
    """
    assert r1.a > 0 and r2.a > 0 and rhs.a > 0
    c = rhs / (2 * r1)
    c_lo = mp.mpf(c.a)
    r1_lo = mp.mpf(r1.a)
    r2_lo = mp.mpf(r2.a)

    a = mp.mpf(a_strip_str)
    assert 0 < a < 1
    oma2 = 1 - a * a
    # Target exponent for e^{-c U^2} and e^{-2 pi a / h}
    log_target = (target_exp + 8) * mp.log(10)
    U = mp.ceil(mp.sqrt(log_target / c_lo) * 10) / 10
    if U < 2:
        U = mp.mpf(2)
    h_max = (2 * mp.pi * a) / (log_target + c_lo * a * a + 10)
    N = int(mp.ceil(U / h_max))
    h = iv.mpf(U) / N

    # Accumulate sum_{k=0}^N' f(k h) (half weight at k=0)
    # Note: int_{-infty}^{infty} f(u) du = 2 * int_0^{infty} f(u) du
    sums = {(m, n): iv.mpf(0) for m in ms for n in ns}
    for k in range(N + 1):
        u = k * h
        w = iv.mpf("0.5") if k == 0 else iv.mpf(1)
        s = 1 + u * u
        D = r1 + r2 * s
        e = iv.exp(-c * s)
        we = w * e
        sqD = iv.sqrt(D)
        s_pows = {m: s ** (-m) for m in ms}
        D_pows = {n: 1 / (sqD * (D ** n)) for n in ns}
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
            # 1. Cauchy strip aliasing bound (for int_{-infty}^{infty}, divided by pi)
            if m >= 0:
                M_a = (e_ca2 / ((oma2 ** m) * (D_strip_lo ** (n + mp.mpf("0.5"))))) * inv_sqrt_pi_c
            else:
                # m == -1
                M_a = (e_ca2 / (D_strip_lo ** (n + mp.mpf("0.5")))) * (1 + a * a + 1 / (2 * c_lo)) * inv_sqrt_pi_c
            alias_err = (2 * M_a) / denom_exp

            # 2. Real-axis truncation tail bound: (2/pi) int_U^infty |f(u)| du
            if m >= 0:
                tail_err = (2 / mp.pi) * (e_cU2 / (((1 + U * U) ** m) * (D_tail_lo ** (n + mp.mpf("0.5"))))) / (2 * c_lo * U)
            else:
                # int_U^infty (1+u^2) e^{-c u^2} du <= ((1+U^2)/(2cU) + 1/(4c^2U)) e^{-c U^2}
                tail_err = (2 / mp.pi) * (e_cU2 / (D_tail_lo ** (n + mp.mpf("0.5")))) * ((1 + U * U) / (2 * c_lo * U) + 1 / (4 * c_lo * c_lo * U))

            tot_err = alias_err + tail_err
            res[(m, n)] = two_h_pi * sums[(m, n)] + iv.mpf([-tot_err, tot_err])
    return res

def eval_p_es_derivs_iv(r1, r2, rhs, need_hess=True):
    """
    Exact mpmath.iv enclosures of p, E_S, and their exact partial derivatives
    wrt (r1, r2, rhs) via the I_{m,n} Gaussian-integral basis.
    """
    ms = (-1, 0, 1, 2) if need_hess else (0, 1, 2)
    ns = (0, 1, 2) if need_hess else (0, 1)
    I = eval_I_basis_iv(r1, r2, rhs, ms=ms, ns=ns)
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
        # dI_{m,n}/dr1 = (c/r1) I_{m-1,n} - (n+1/2) I_{m,n+1}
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

def spectral_from_alp_iv(alp, A0, K2, alpha0, s_v2):
    """Exact interval map alpha -> (bet, r1, r2, r1_a, r2_a, r1_aa, r2_aa)."""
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

def saddle_F_and_J_iv(alp, kap, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True):
    """
    Exact analytical 2D saddle system F(alp, kap) = (F1, F2) = (0, 0):
      F1 = (1 - kap * B) * p(alp, kap) - B * E_S(alp, kap)
      F2 = dE_S/dalpha(alp, kap)
    """
    bet, r1, r2, r1_a, r2_a, r1_aa, r2_aa = spectral_from_alp_iv(alp, A0_iv, K2_iv, alpha0_iv, s_v2_iv)
    rhs = 2 * kap + alp / s_v2_iv
    rhs_a = 1 / s_v2_iv
    rhs_k = iv.mpf(2)

    d = eval_p_es_derivs_iv(r1, r2, rhs, need_hess=need_J)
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
    es_ak = -p_a  # exact identity: dE_S/dkappa == -p
    return (F1, F2), ((F1_a, F1_k), (es_aa, es_ak)), d, bet, r1, r2, rhs

def krawczyk_2d_certify(alp_seed, kap_seed, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv,
                        init_hw="1e-18", target_width="1e-55", max_iter=15):
    """
    True 2D Krawczyk existence, uniqueness, and contraction certificate in mpmath.iv (dps=80).
    Returns (alp_iv, kap_iv, iters, contract_ratio).
    """
    # Step 1: polish point seed with plain Newton in dps=80 (seed only, NOT certified!)
    a_s, k_s = mp.mpf(alp_seed), mp.mpf(kap_seed)
    for _ in range(10):
        (f1, f2), ((j11, j12), (j21, j22)), *_ = saddle_F_and_J_iv(
            iv.mpf(a_s), iv.mpf(k_s), B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True
        )
        fv1, fv2 = iv_mid(f1), iv_mid(f2)
        m11, m12, m21, m22 = iv_mid(j11), iv_mid(j12), iv_mid(j21), iv_mid(j22)
        det = m11 * m22 - m12 * m21
        da = -(m22 * fv1 - m12 * fv2) / det
        dk = -(-m21 * fv1 + m11 * fv2) / det
        a_s += da
        k_s += dk
        if max(abs(da), abs(dk)) < mp.mpf("1e-72"):
            break

    # Step 2: certify existence & uniqueness via 2D Krawczyk on X = [a_s +- hw] x [k_s +- hw]
    hw = mp.mpf(init_hw)
    A = iv.mpf([a_s - hw, a_s + hw])
    K = iv.mpf([k_s - hw, k_s + hw])
    certified = False
    rho_inf = mp.mpf("inf")
    it = 0

    for it in range(1, max_iter + 1):
        ma = iv.mpf(iv_mid(A))
        mk = iv.mpf(iv_mid(K))
        (Fm1, Fm2), ((Jm11, Jm12), (Jm21, Jm22)), *_ = saddle_F_and_J_iv(
            ma, mk, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True
        )
        # Point preconditioner Y ~ J(m)^{-1}
        m11, m12, m21, m22 = iv_mid(Jm11), iv_mid(Jm12), iv_mid(Jm21), iv_mid(Jm22)
        det = m11 * m22 - m12 * m21
        Y11, Y12 = iv.mpf(m22 / det), iv.mpf(-m12 / det)
        Y21, Y22 = iv.mpf(-m21 / det), iv.mpf(m11 / det)

        # Interval Jacobian over ENTIRE box X = (A, K)
        _, ((J11, J12), (J21, J22)), *_ = saddle_F_and_J_iv(
            A, K, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True
        )

        # M = I - Y * J(X)
        M11 = 1 - (Y11 * J11 + Y12 * J21)
        M12 = -(Y11 * J12 + Y12 * J22)
        M21 = -(Y21 * J11 + Y22 * J21)
        M22 = 1 - (Y21 * J12 + Y22 * J22)

        # Infinity norm upper bound on M = I - Y J(X)
        r1_norm = mp.mpf(abs(M11).b) + mp.mpf(abs(M12).b)
        r2_norm = mp.mpf(abs(M21).b) + mp.mpf(abs(M22).b)
        rho_inf = max(r1_norm, r2_norm)

        # K(X) = m - Y F(m) + M (X - m)
        dA = A - ma
        dK = K - mk
        KA = ma - (Y11 * Fm1 + Y12 * Fm2) + (M11 * dA + M12 * dK)
        KK = mk - (Y21 * Fm1 + Y22 * Fm2) + (M21 * dA + M22 * dK)

        inside = (mp.mpf(KA.a) > mp.mpf(A.a) and mp.mpf(KA.b) < mp.mpf(A.b)
                  and mp.mpf(KK.a) > mp.mpf(K.a) and mp.mpf(KK.b) < mp.mpf(K.b))
        if not inside:
            raise AssertionError(
                f"Krawczyk containment FAILED at iter {it}: "
                f"A={fmt_iv(A, 12)}, KA={fmt_iv(KA, 12)}, K={fmt_iv(K, 12)}, KK={fmt_iv(KK, 12)}"
            )
        certified = True
        A = KA
        K = KK
        w_max = max(iv_width(A), iv_width(K))
        if w_max < mp.mpf(target_width):
            break

    assert certified and max(iv_width(A), iv_width(K)) < mp.mpf(target_width), (
        f"Krawczyk did not reach target width {target_width}: got {mp.nstr(max(iv_width(A), iv_width(K)), 6)}"
    )
    return A, K, it, rho_inf

def p_quad_w_mp(r1, r2, rhs):
    def integrand(w):
        if w >= 1:
            return mp.mpf(0)
        omw2 = 1 - w * w
        if omw2 <= 0:
            return mp.mpf(0)
        return mp.sqrt(r1) * mp.exp(-rhs / (2 * r1 * omw2)) / mp.sqrt(r2 + r1 * omw2)
    return (2 / mp.pi) * mp.quad(integrand, [0, 1])

def p_quad_iv_midpoint(r1, r2, rhs, N=64):
    th0 = iv.atan2(iv.sqrt(r1), iv.sqrt(r2))
    h = th0 / N
    acc = iv.mpf(0)
    two_pi = 2 / iv.pi
    for j in range(N):
        t_lo = j * h
        t_hi = (j + 1) * h
        t_mid = (t_lo + t_hi) / 2
        T_sub = iv.mpf([t_lo.a, t_hi.b])
        c_sub, s_sub = iv.cos(T_sub), iv.sin(T_sub)
        a_sub = r1 * c_sub * c_sub - r2 * s_sub * s_sub
        if a_sub.a <= iv.mpf("0.05") * r1.a:
            c_l, s_l = iv.cos(t_lo), iv.sin(t_lo)
            a_l = r1 * c_l * c_l - r2 * s_l * s_l
            g_l = iv.exp(-rhs / (2 * a_l)) if a_l.a > 0 else iv.mpf(1)
            c_h, s_h = iv.cos(t_hi), iv.sin(t_hi)
            a_h = r1 * c_h * c_h - r2 * s_h * s_h
            g_h = iv.exp(-rhs / (2 * a_h)) if a_h.a > 0 else iv.mpf(0)
            acc += h * iv.mpf([g_h.a, g_l.b])
            continue
        c_m, s_m = iv.cos(t_mid), iv.sin(t_mid)
        a_m = r1 * c_m * c_m - r2 * s_m * s_m
        g_m = iv.exp(-rhs / (2 * a_m))
        ap = -(r1 + r2) * iv.sin(2 * T_sub)
        app = -2 * (r1 + r2) * iv.cos(2 * T_sub)
        Lp = rhs * ap / (2 * a_sub * a_sub)
        Lpp = rhs * (app * a_sub - 2 * ap * ap) / (2 * a_sub**3)
        g_sub = iv.exp(-rhs / (2 * a_sub))
        gpp_sub = g_sub * (Lpp + Lp * Lp)
        m = abs(gpp_sub).b
        rem = (h**3 / 24) * iv.mpf([-m, m])
        acc += h * g_m + rem
    return two_pi * acc

def p_hessian_iv_2d(r1, r2, r1_g, r2_g, r1_h, r2_h, rhs, N=64):
    acc_LL = iv.mpf(0)
    acc_LI = iv.mpf(0)
    acc_II = iv.mpf(0)
    h = iv.mpf(1) / N

    r1_L, r1_I = r1_g
    r2_L, r2_I = r2_g
    r1_LL, r1_LI, r1_II = r1_h
    r2_LL, r2_LI, r2_II = r2_h

    def partial_L_I_uu(F, D, omw2, rp1, rp2, rpp1, rpp2):
        Dp = rp2 + rp1 * omw2
        Dpp = rpp2 + rpp1 * omw2
        Lu = (rp1 / (2 * r1) + rhs * rp1 / (2 * r1 * r1 * omw2) - Dp / (2 * D))
        Luu = ((rpp1 * r1 - rp1 * rp1) / (2 * r1 * r1)
               + rhs * (rpp1 * r1 - 2 * rp1 * rp1) / (2 * r1**3 * omw2)
               - (Dpp * D - Dp * Dp) / (2 * D * D))
        return F * (Luu + Lu * Lu)

    for j in range(N):
        w_lo = j * h
        w_hi = (j + 1) * h
        W = iv.mpf([w_lo.a, w_hi.b])
        omw2 = 1 - W * W
        if omw2.a <= 0:
            t_hi = (1 - w_lo * w_lo).b
            c_lo = (rhs / (2 * r1)).a
            assert 4 * t_hi < c_lo, f"Endpoint t_hi={float(t_hi)} too large vs c_lo/4={float(c_lo/4)}"
            e_hi = iv.exp(-c_lo / t_hi).b
            den_lo = iv.sqrt(r2).a
            t_inv = 1 / iv.mpf(t_hi)
            scale = max(
                (abs(r1_L) + abs(r1_I) + abs(r2_L) + abs(r2_I) +
                 abs(r1_LL) + abs(r1_LI) + abs(r1_II) +
                 abs(r2_LL) + abs(r2_LI) + abs(r2_II) + 1).b,
                mp.mpf(1)
            )
            mag = (iv.sqrt(r1).b / den_lo) * e_hi * ((1 + c_lo * t_inv).b ** 2) * 100 * (scale ** 2)
            box = (w_hi - w_lo) * iv.mpf([-mag, mag])
            acc_LL += box
            acc_LI += box
            acc_II += box
            continue
        D = r2 + r1 * omw2
        F = iv.sqrt(r1) * iv.exp(-rhs / (2 * r1 * omw2)) / iv.sqrt(D)
        acc_LL += (w_hi - w_lo) * partial_L_I_uu(F, D, omw2, r1_L, r2_L, r1_LL, r2_LL)
        acc_II += (w_hi - w_lo) * partial_L_I_uu(F, D, omw2, r1_I, r2_I, r1_II, r2_II)
        DL = r2_L + r1_L * omw2
        DI = r2_I + r1_I * omw2
        DLI = r2_LI + r1_LI * omw2
        LL = r1_L / (2 * r1) + rhs * r1_L / (2 * r1 * r1 * omw2) - DL / (2 * D)
        LI = r1_I / (2 * r1) + rhs * r1_I / (2 * r1 * r1 * omw2) - DI / (2 * D)
        L_LI = ((r1_LI * r1 - r1_L * r1_I) / (2 * r1 * r1)
                + rhs * (r1_LI * r1 - 2 * r1_L * r1_I) / (2 * r1**3 * omw2)
                - (DLI * D - DL * DI) / (2 * D * D))
        acc_LI += (w_hi - w_lo) * F * (L_LI + LL * LI)

    c = 2 / iv.pi
    return c * acc_LL, c * acc_LI, c * acc_II

def setup_and_krawczyk(v_str="0.20", alp_guess=None, kap_guess=None, verbose=True):
    a_iv, Sig_iv, sz_iv = iv.mpf("0.3"), iv.mpf("1.0"), iv.mpf("1.0")
    k_iv, f_iv, tau_iv = iv.mpf("0.05"), iv.mpf("0.20"), iv.mpf("0.10")
    v_iv = iv.mpf(v_str)
    a_mp, Sig_mp, k_mp, f_mp = mp.mpf("0.3"), mp.mpf("1.0"), mp.mpf("0.05"), mp.mpf("0.20")

    def l_mp(u): return mp.sqrt(Sig_mp - 2 * a_mp * u)
    def l_iv(u): return iv.sqrt(Sig_iv - 2 * a_iv * u)
    def J_exec_iv(u, T): return l_iv(u) * sz_iv - l_iv(u)**2 / (2 * T * u)

    v0_iv = certify_iv_root(
        lambda u: l_mp(u) * (1 - mp.sqrt(2 * k_mp / u)) - f_mp,
        lambda u: l_iv(u) * (1 - iv.sqrt(2 * k_iv / u)) - f_iv,
        "0.16"
    )
    T_iv = l_iv(v0_iv) / iv.sqrt(2 * k_iv * v0_iv)
    T_mp = iv_mid(T_iv)
    w_iv = certify_iv_root(
        lambda u: l_mp(u) / (2 * a_mp * u**2) - T_mp,
        lambda u: l_iv(u) / (2 * a_iv * u**2) - T_iv,
        "0.44"
    )

    l_v_iv = l_iv(v_iv)
    b_v_iv = l_v_iv / (v_iv * sz_iv)
    d_v_iv = a_iv + b_v_iv * l_v_iv / sz_iv
    I_v0_iv = l_v_iv / (2 * d_v_iv)
    J_0_iv = J_exec_iv(v_iv, T_iv)
    B_iv = J_0_iv - k_iv * T_iv - f_iv
    s_v2_iv = tau_iv**2 + v_iv - l_v_iv**2 / (2 * d_v_iv)
    s_v_iv = iv.sqrt(s_v2_iv)

    c_g_iv = (a_iv - l_v_iv / (2 * T_iv * v_iv**2)) / d_v_iv
    ell0_iv = 1 / c_g_iv
    A0_iv = (a_iv / (2 * d_v_iv**2)) * ell0_iv**2
    K2_iv = d_v_iv / (2 * l_v_iv**2)
    alpha0_iv = -l_v_iv * ell0_iv / d_v_iv

    # Find rough starting guess if not supplied
    if alp_guess is None or kap_guess is None:
        a_m = iv_mid(alpha0_iv)
        B_m = iv_mid(B_iv)
        sv2_m = iv_mid(s_v2_iv)
        A0_m = iv_mid(A0_iv)
        K2_m = iv_mid(K2_iv)

        def _p_es_m(alp, kap):
            bet2 = A0_m + K2_m * (alp - a_m)**2
            disc = mp.sqrt(alp**2 + 4 * sv2_m * bet2)
            r1 = (alp + disc) / (2 * sv2_m)
            r2 = (disc - alp) / (2 * sv2_m)
            rhs = 2 * kap + alp / sv2_m
            def ip(th):
                aa = r1 * mp.cos(th)**2 - r2 * mp.sin(th)**2
                return mp.exp(-rhs / (2 * aa)) if aa > 0 else mp.mpf(0)
            def ies(th):
                aa = r1 * mp.cos(th)**2 - r2 * mp.sin(th)**2
                return aa * mp.exp(-rhs / (2 * aa)) if aa > 0 else mp.mpf(0)
            th0 = mp.atan(mp.sqrt(r1 / r2))
            return (2 / mp.pi) * mp.quad(ip, [0, th0]), (2 / mp.pi) * mp.quad(ies, [0, th0])

        def _z_of(alp):
            def foc(kap):
                p0, es = _p_es_m(alp, kap)
                return (1 - kap * B_m) * p0 - B_m * es
            kap = mp.findroot(foc, mp.mpf("11.0"))
            p0, _ = _p_es_m(alp, kap)
            return B_m / p0, kap

        def _dz(alp):
            h = mp.mpf("1e-6")
            return (_z_of(alp + h)[0] - _z_of(alp - h)[0]) / (2 * h)

        alp_g = mp.findroot(_dz, mp.mpf("0.12"))
        _, kap_g = _z_of(alp_g)
        alp_guess = mp.nstr(alp_g, 20)
        kap_guess = mp.nstr(kap_g, 20)

    # True 2D Krawczyk certification in mpmath.iv (dps = 80)
    t_k = time.time()
    alp_iv, kap_iv, n_it, rho_inf = krawczyk_2d_certify(
        alp_guess, kap_guess, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv,
        init_hw="1e-18", target_width="1e-55"
    )
    dt_k = time.time() - t_k

    # Derive EVERY contract quantity from the ONE unified (alp_iv, kap_iv) box
    bet_iv, r1_iv, r2_iv, _, _, _, _ = spectral_from_alp_iv(alp_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv)
    e1_iv = r1_iv
    e2_iv = -r2_iv
    rhs_iv = 2 * kap_iv + (e1_iv + e2_iv)
    I_p_es = eval_p_es_derivs_iv(r1_iv, r2_iv, rhs_iv, need_hess=False)
    p0_iv = I_p_es["p"]
    es0_iv = I_p_es["es"]
    z_B_iv = B_iv / p0_iv

    c_plus_iv = a_iv * ell0_iv / d_v_iv
    c_minus_iv = -2 * d_v_iv * (alp_iv / (2 * l_v_iv) + ell0_iv / (2 * d_v_iv))
    norm_k_iv = iv.sqrt(c_plus_iv**2 / (2 * a_iv) + c_minus_iv**2 / (2 * d_v_iv))

    if verbose:
        print(f"v        = {v_str}")
        print(f"B(v)     = {fmt_iv(B_iv, 20)}")
        print(f"s_v^2    = {fmt_iv(s_v2_iv, 20)}")
        print(f"Krawczyk 2D certified in {n_it} iterations ({dt_k:.2f}s), ||I - Y J(X)||_inf <= {mp.nstr(rho_inf, 6)}")
        print(f"  alpha_B* in {fmt_iv(alp_iv, 32)}")
        print(f"    width(alp_iv) = {mp.nstr(iv_width(alp_iv), 6)}  (< 1e-55: {iv_width(alp_iv) < mp.mpf('1e-55')})")
        print(f"  kappa*   in {fmt_iv(kap_iv, 32)}")
        print(f"    width(kap_iv) = {mp.nstr(iv_width(kap_iv), 6)}  (< 1e-55: {iv_width(kap_iv) < mp.mpf('1e-55')})")
        print(f"  beta_B*  in {fmt_iv(bet_iv, 24)}  (width = {mp.nstr(iv_width(bet_iv), 6)})")
        print(f"  ||k*||   in {fmt_iv(norm_k_iv, 24)}")
        print(f"  rhs*     in {fmt_iv(rhs_iv, 24)}  (width = {mp.nstr(iv_width(rhs_iv), 6)})")
        print(f"  p0*      in {fmt_iv(p0_iv, 24)}  (width = {mp.nstr(iv_width(p0_iv), 6)})")
        print(f"  E_S*     in {fmt_iv(es0_iv, 24)}  (width = {mp.nstr(iv_width(es0_iv), 6)})")
        print(f"  z_B*     in {fmt_iv(z_B_iv, 24)}  (width = {mp.nstr(iv_width(z_B_iv), 6)})")
        # Direct residual check at unified box
        F1_box, F2_box, *_ = saddle_F_and_J_iv(alp_iv, kap_iv, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=False)
        print(f"  F1(X)    in {fmt_iv(F1_box, 8)}  (contains 0: {F1_box.a <= 0 <= F1_box.b})")
        print(f"  F2(X)    in {fmt_iv(F2_box, 8)}  (contains 0: {F2_box.a <= 0 <= F2_box.b})")

    return {
        "v_str": v_str,
        "a_iv": a_iv, "Sig_iv": Sig_iv, "k_iv": k_iv, "f_iv": f_iv, "tau_iv": tau_iv, "v_iv": v_iv,
        "v0_iv": v0_iv, "T_iv": T_iv, "w_iv": w_iv,
        "l_v_iv": l_v_iv, "b_v_iv": b_v_iv, "d_v_iv": d_v_iv, "I_v0_iv": I_v0_iv,
        "J_0_iv": J_0_iv, "B_iv": B_iv, "s_v2_iv": s_v2_iv, "s_v_iv": s_v_iv,
        "c_g_iv": c_g_iv, "ell0_iv": ell0_iv, "A0_iv": A0_iv, "K2_iv": K2_iv, "alpha0_iv": alpha0_iv,
        "alp_iv": alp_iv, "bet_iv": bet_iv, "kap_iv": kap_iv, "rhs_iv": rhs_iv,
        "p0_iv": p0_iv, "es0_iv": es0_iv, "z_B_iv": z_B_iv,
        "c_plus_iv": c_plus_iv, "c_minus_iv": c_minus_iv,
        "krawczyk_iters": n_it, "krawczyk_rho": rho_inf,
    }

def _ser_iv(x):
    return (mp.nstr(mp.mpf(x.a), 85), mp.nstr(mp.mpf(x.b), 85))

def _deser_iv(pair):
    return iv.mpf([mp.mpf(pair[0]), mp.mpf(pair[1])])

def _eval_hess_D_ub_iv(L0_box, Iv_box, P):
    a_iv, d_v_iv, l_v_iv, I_v0_iv = P["a_iv"], P["d_v_iv"], P["l_v_iv"], P["I_v0_iv"]
    T_iv, rhs_iv, z_B_iv = P["T_iv"], P["rhs_iv"], P["z_B_iv"]
    c_r1, c_r2, c_d1, c_d2 = P["c_r1"], P["c_r2"], P["c_d1"], P["c_d2"]
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]

    P11 = (1 - L0_box**2) / (2 * a_iv)
    P12 = (P11 - L0_box * Iv_box) / (a_iv + d_v_iv)
    P22 = (2 * P12 - Iv_box**2) / (2 * d_v_iv)
    detP = P11 * P22 - P12**2
    assert P11.a > 0 and P22.a > 0 and detP.a > 0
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
    assert ds.a > 0 and U.a > 0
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
    q1_g = ((tr_L + sqU_L) / 2, (tr_I + sqU_I) / 2)
    q2_g = ((sqU_L - tr_L) / 2, (sqU_I - tr_I) / 2)
    q1_h = (sqU_LL / 2, sqU_LI / 2, sqU_II / 2)
    q2_h = (sqU_LL / 2, sqU_LI / 2, sqU_II / 2)

    p_LL, p_LI, p_II = p_hessian_iv_2d(q1, q2, q1_g, q2_g, q1_h, q2_h, rhs_iv, N=64)
    return G_LL - z_B_iv * p_LL, G_LI - z_B_iv * p_LI, G_II - z_B_iv * p_II

def _unpack_params(ps):
    mp.mp.dps = 80
    mp.iv.dps = 80
    return {k: _deser_iv(v) for k, v in ps.items()}

def _hess_worker(args):
    ps, dL0_s, dL1_s, dI0_s, dI1_s = args
    P = _unpack_params(ps)
    h_stack = [(mp.mpf(dL0_s), mp.mpf(dL1_s), mp.mpf(dI0_s), mp.mpf(dI1_s))]
    leaves = 0
    max_HLL = mp.mpf("-inf")
    max_HII = mp.mpf("-inf")
    min_detH = mp.mpf("inf")
    while h_stack:
        dL0, dL1, dI0, dI1 = h_stack.pop()
        L0_b = P["l_v_iv"] + iv.mpf([dL0, dL1])
        Iv_b = P["I_v0_iv"] + iv.mpf([dI0, dI1])
        H_LL, H_LI, H_II = _eval_hess_D_ub_iv(L0_b, Iv_b, P)
        detH = H_LL * H_II - H_LI * H_LI
        if H_LL.b < 0 and H_II.b < 0 and detH.a > 0:
            leaves += 1
            max_HLL = max(max_HLL, mp.mpf(H_LL.b))
            max_HII = max(max_HII, mp.mpf(H_II.b))
            min_detH = min(min_detH, mp.mpf(detH.a))
        else:
            assert max(dL1 - dL0, dI1 - dI0) > mp.mpf("1e-5")
            if (dL1 - dL0) >= (dI1 - dI0):
                m = (dL0 + dL1) / 2
                h_stack.append((m, dL1, dI0, dI1))
                h_stack.append((dL0, m, dI0, dI1))
            else:
                m = (dI0 + dI1) / 2
                h_stack.append((dL0, dL1, m, dI1))
                h_stack.append((dL0, dL1, dI0, m))
    return leaves, mp.nstr(max_HLL, 40), mp.nstr(max_HII, 40), mp.nstr(min_detH, 40)

def _strip_worker(args):
    ps, boxes_s, max_boxes, min_size_s = args
    P = _unpack_params(ps)
    a_iv, d_v_iv, l_v_iv, I_v0_iv = P["a_iv"], P["d_v_iv"], P["l_v_iv"], P["I_v0_iv"]
    J_0_iv, B_iv, T_iv = P["J_0_iv"], P["B_iv"], P["T_iv"]
    rhs_iv, p0_iv, z_B_iv = P["rhs_iv"], P["p0_iv"], P["z_B_iv"]
    c_r1, c_r2, c_d1, c_d2 = P["c_r1"], P["c_r2"], P["c_d1"], P["c_d2"]
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]
    min_size = mp.mpf(min_size_s)
    neg_B = mp.mpf((-B_iv).b)
    p0_b = mp.mpf(p0_iv.b)
    z_a = mp.mpf(z_B_iv.a)
    z_b = mp.mpf(z_B_iv.b)
    rhs_b = iv.mpf(rhs_iv.b)

    stack = [(mp.mpf(b[0]), mp.mpf(b[1]), mp.mpf(b[2]), mp.mpf(b[3])) for b in boxes_s]
    counts = {"INFEAS_P": 0, "PROFIT_BELOW_B": 0, "INFEAS_SIG": 0, "D_NEG": 0, "OPEN": 0}
    max_D_neg = mp.mpf("-inf")
    worst_box = None
    open_sample = []

    while stack and sum(counts.values()) < max_boxes:
        l0, l1, i0, i1 = stack.pop()
        Lb = iv.mpf([l0, l1])
        Ib = iv.mpf([i0, i1])

        P11 = (1 - Lb**2) / (2 * a_iv)
        P12 = (P11 - Lb * Ib) / (a_iv + d_v_iv)
        P22 = (2 * P12 - Ib**2) / (2 * d_v_iv)
        detP = P11 * P22 - P12**2
        if P11.b <= 0 or P22.b <= 0 or detP.b <= 0:
            counts["INFEAS_P"] += 1
            continue

        if (Lb - J_0_iv).b < neg_B:
            counts["PROFIT_BELOW_B"] += 1
            continue

        t1 = (2 * a_iv * Lb * Lb) / (1 - Lb * Lb)
        sq = P11 * Ib - P12 * Lb
        if sq.a > 0:
            sq2_lo = mp.mpf(sq.a) * mp.mpf(sq.a)
        elif sq.b < 0:
            sq2_lo = mp.mpf(sq.b) * mp.mpf(sq.b)
        else:
            sq2_lo = mp.mpf(0)

        G_ub_hi = None
        if detP.a > 0 and P11.a > 0 and P22.a > 0:
            t2_lo = sq2_lo / (mp.mpf(P11.b) * mp.mpf(detP.b))
            G_ub_hi = mp.mpf((Lb - J_0_iv).b) - (mp.mpf(t1.a) + t2_lo) / (2 * mp.mpf(T_iv.b))
            Lm = iv.mpf((l0 + l1) / 2)
            Im = iv.mpf((i0 + i1) / 2)
            P11m = (1 - Lm**2) / (2 * a_iv)
            P12m = (P11m - Lm * Im) / (a_iv + d_v_iv)
            P22m = (2 * P12m - Im**2) / (2 * d_v_iv)
            detPm = P11m * P22m - P12m**2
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
                counts["PROFIT_BELOW_B"] += 1
                continue
        else:
            if P11.a > 0 and detP.b > 0:
                t2_lo = sq2_lo / (mp.mpf(P11.b) * mp.mpf(detP.b))
                G_ub_hi = mp.mpf((Lb - J_0_iv).b) - (mp.mpf(t1.a) + t2_lo) / (2 * mp.mpf(T_iv.b))
                if G_ub_hi < neg_B:
                    counts["PROFIT_BELOW_B"] += 1
                    continue
            G_ub_hi = None

        dL_b = Lb - l_v_iv
        dI_b = Ib - I_v0_iv
        r_off = c_r1 * dL_b + c_r2 * dI_b
        d_diag = 1 + c_d1 * dL_b + c_d2 * dI_b
        ds = d_diag - r_off**2
        if d_diag.b <= 0 or ds.b <= 0:
            counts["INFEAS_SIG"] += 1
            continue

        if G_ub_hi is not None and ds.a > 0:
            tr = kb * r_off + ka * d_diag
            detQ = -kb2 * ds
            U = tr**2 - 4 * detQ
            if U.a > 0:
                sqU = iv.sqrt(U)
                q1 = (tr + sqU) / 2
                q2 = (sqU - tr) / 2
                if q1.a > 0 and q2.a > 0:
                    D_hi = None
                    for N_q in (8, 24, 64, 128):
                        p_enc = p_quad_iv_midpoint(iv.mpf(q1.a), iv.mpf(q2.b), rhs_b, N=N_q)
                        dp_lo = mp.mpf(p_enc.a) - p0_b
                        z_eff = z_a if dp_lo >= 0 else z_b
                        D_hi = G_ub_hi - z_eff * dp_lo
                        if D_hi < 0:
                            break
                        if z_b * mp.mpf(p_enc.delta) < D_hi * mp.mpf("0.5"):
                            break
                    if D_hi < 0:
                        counts["D_NEG"] += 1
                        if D_hi > max_D_neg:
                            max_D_neg = D_hi
                            worst_box = (mp.nstr(l0, 12), mp.nstr(l1, 12), mp.nstr(i0, 12), mp.nstr(i1, 12))
                        continue

        if max(l1 - l0, i1 - i0) <= min_size:
            counts["OPEN"] += 1
            if len(open_sample) < 3:
                open_sample.append((mp.nstr(l0, 12), mp.nstr(l1, 12), mp.nstr(i0, 12), mp.nstr(i1, 12)))
            continue

        if (l1 - l0) >= (i1 - i0):
            m = (l0 + l1) / 2
            stack.append((m, l1, i0, i1))
            stack.append((l0, m, i0, i1))
        else:
            m = (i0 + i1) / 2
            stack.append((l0, l1, m, i1))
            stack.append((l0, l1, i0, m))

    while stack:
        counts["OPEN"] += 1
        b = stack.pop()
        if len(open_sample) < 3:
            open_sample.append((mp.nstr(b[0], 12), mp.nstr(b[1], 12), mp.nstr(b[2], 12), mp.nstr(b[3], 12)))

    return counts, mp.nstr(max_D_neg, 20), worst_box, open_sample

def enclose_Iv_bounds_iv(L_lo_mp, L_hi_mp, a_iv, d_v_iv, M=256):
    """
    Rigorous analytical mpmath.iv enclosure of [min I_v^-, max I_v^+] over L0 in [L_lo, L_hi]
    from the det(P_x) = 0 quadratic c2*Iv^2 + c1*Iv + c0 = 0 (NO grid padding!).
    Also verifies that the removable 0/0 locus P11*Iv - P12*L0 = 0 has det(P_x) > 0 everywhere.
    """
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
        assert c2.b < 0, f"c2 not strictly negative on {Lb}: {c2}"
        disc = c1 * c1 - 4 * c2 * c0
        assert disc.a > 0, f"discriminant not strictly positive on {Lb}: {disc}"
        sq_disc = iv.sqrt(disc)
        # Since c2 < 0: root_minus = (-c1 + sq_disc)/(2 c2) < (-c1 - sq_disc)/(2 c2) = root_plus
        r_minus = (-c1 + sq_disc) / (2 * c2)
        r_plus = (-c1 - sq_disc) / (2 * c2)
        Iv_lo_out = min(Iv_lo_out, mp.mpf(r_minus.a))
        Iv_hi_out = max(Iv_hi_out, mp.mpf(r_plus.b))

        # Check removable 0/0 locus: P11*Iv - P12*L0 = 0 <=> Iv = L0*P11 / (a + d_v + L0^2)
        Iv_rem = (Lb * P11) / (ad_iv + Lb * Lb)
        P12_rem = (P11 - Lb * Iv_rem) / ad_iv
        P22_rem = (2 * P12_rem - Iv_rem * Iv_rem) / (2 * d_v_iv)
        det_rem = P11 * P22_rem - P12_rem * P12_rem
        min_det_removable = min(min_det_removable, mp.mpf(det_rem.a))

    assert min_det_removable > 0, f"Removable 0/0 locus reached det(P)=0: {min_det_removable}"
    return Iv_lo_out, Iv_hi_out, min_det_removable

def certify_global_h2(W, r0_str="0.001", min_size_str="2e-5", max_workers=12):
    t0 = time.time()
    v_str = W["v_str"]
    a_iv, d_v_iv, l_v_iv, I_v0_iv = W["a_iv"], W["d_v_iv"], W["l_v_iv"], W["I_v0_iv"]
    J_0_iv, B_iv, T_iv = W["J_0_iv"], W["B_iv"], W["T_iv"]
    s_v2_iv, s_v_iv = W["s_v2_iv"], W["s_v_iv"]
    # ONE unified Krawczyk saddle box feeds BOTH Step 3B and Step 3C!
    alp_iv = W["alp_iv"]
    bet_iv = W["bet_iv"]
    rhs_iv = W["rhs_iv"]
    p0_iv = W["p0_iv"]
    z_B_iv = W["z_B_iv"]
    cp_iv = W["c_plus_iv"]
    cm_iv = W["c_minus_iv"]

    # Step 3A: Exact 1D Cauchy-Schwarz elimination
    a_mp, T_mp = iv_mid(a_iv), iv_mid(T_iv)
    thresh_mp = iv_mid(J_0_iv - B_iv)
    def g1d_mp(L0): return L0 - a_mp * L0**2 / (T_mp * (1 - L0**2)) - thresh_mp
    def g1d_iv(L0): return L0 - a_iv * L0**2 / (T_iv * (1 - L0**2)) - (J_0_iv - B_iv)

    # Find rough 1D roots around l_v
    lv_m = iv_mid(l_v_iv)
    # Scan for sign changes on (0.01, lv) and (lv, 0.999)
    L_lo_seed, L_hi_seed = None, None
    prev_x = mp.mpf("0.01")
    prev_f = g1d_mp(prev_x)
    for k in range(1, 100):
        x = mp.mpf("0.01") + (mp.mpf("0.999") - mp.mpf("0.01")) * k / 100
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
    L_lo = mp.mpf(L_lo_iv.a)
    L_hi = mp.mpf(L_hi_iv.b)

    # Analytical mpmath.iv enclosure of [Iv_lo, Iv_hi] (NO grid padding!)
    Iv_lo_iv, Iv_hi_iv, min_det_rem = enclose_Iv_bounds_iv(L_lo, L_hi, a_iv, d_v_iv, M=256)

    print(f"\nStep 3A (v={v_str}) — Exact 1D Cauchy-Schwarz + Analytical mpmath.iv [Iv_lo, Iv_hi] (M=256, zero padding):")
    print(f"  L0 in [{mp.nstr(L_lo, 14)}, {mp.nstr(L_hi, 14)}]")
    print(f"  Iv in [{mp.nstr(Iv_lo_iv, 14)}, {mp.nstr(Iv_hi_iv, 14)}]  (analytical outer enclosure)")
    print(f"  Removable 0/0 locus min det(P_x) >= {mp.nstr(min_det_rem, 8)} > 0  [PASS]")

    c_r1 = cp_iv / (2 * a_iv * bet_iv * s_v_iv)
    c_r2 = cm_iv / (bet_iv * s_v_iv)
    c_d1 = -l_v_iv / (a_iv * s_v2_iv)
    c_d2 = -2 * l_v_iv / s_v2_iv
    kb = 2 * bet_iv / s_v_iv
    ka = alp_iv / s_v2_iv
    kb2 = (bet_iv / s_v_iv)**2

    ps = {
        "a_iv": _ser_iv(a_iv), "d_v_iv": _ser_iv(d_v_iv), "l_v_iv": _ser_iv(l_v_iv),
        "I_v0_iv": _ser_iv(I_v0_iv), "J_0_iv": _ser_iv(J_0_iv), "B_iv": _ser_iv(B_iv),
        "T_iv": _ser_iv(T_iv), "rhs_iv": _ser_iv(rhs_iv), "p0_iv": _ser_iv(p0_iv),
        "z_B_iv": _ser_iv(z_B_iv), "c_r1": _ser_iv(c_r1), "c_r2": _ser_iv(c_r2),
        "c_d1": _ser_iv(c_d1), "c_d2": _ser_iv(c_d2), "kb": _ser_iv(kb), "ka": _ser_iv(ka),
        "kb2": _ser_iv(kb2),
    }

    # Step 3B: Unified Krawczyk box Hessian certification on [-r0, r0]^2
    r0 = mp.mpf(r0_str)
    n_h = 4
    h_step = (2 * r0) / n_h
    h_tasks = [
        (ps, mp.nstr(-r0 + i * h_step, 40), mp.nstr(-r0 + (i + 1) * h_step, 40),
             mp.nstr(-r0 + j * h_step, 40), mp.nstr(-r0 + (j + 1) * h_step, 40))
        for i in range(n_h) for j in range(n_h)
    ]
    print(f"Step 3B (v={v_str}) — Adaptive negative definiteness of Hess D_ub on [-{mp.nstr(r0,4)}, {mp.nstr(r0,4)}]^2:", flush=True)
    t_b = time.time()
    h_leaves = 0
    max_HLL = mp.mpf("-inf")
    max_HII = mp.mpf("-inf")
    min_detH = mp.mpf("inf")
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        for leaves, hll_s, hii_s, deth_s in ex.map(_hess_worker, h_tasks):
            h_leaves += leaves
            max_HLL = max(max_HLL, mp.mpf(hll_s))
            max_HII = max(max_HII, mp.mpf(hii_s))
            min_detH = min(min_detH, mp.mpf(deth_s))
    print(f"  CERTIFIED over {h_leaves} disjoint sub-boxes in {time.time()-t_b:.1f}s: "
          f"max H_LL <= {fnum(max_HLL, 10)} < 0, max H_II <= {fnum(max_HII, 10)} < 0, "
          f"min det(Hess) >= {fnum(min_detH, 10)} > 0", flush=True)

    # Step 3C: Unified Krawczyk box 2D quadtree on complement of [-r0, r0]^2
    inner_L_lo = mp.mpf(l_v_iv.a) - r0
    inner_L_hi = mp.mpf(l_v_iv.b) + r0
    inner_I_lo = mp.mpf(I_v0_iv.a) - r0
    inner_I_hi = mp.mpf(I_v0_iv.b) + r0

    def ser_box(l0, l1, i0, i1):
        return (mp.nstr(l0, 50), mp.nstr(l1, 50), mp.nstr(i0, 50), mp.nstr(i1, 50))

    strip_tasks = []
    n_left = 24
    for s in range(n_left):
        a0 = L_lo + (inner_L_lo - L_lo) * s / n_left
        a1 = L_lo + (inner_L_lo - L_lo) * (s + 1) / n_left
        strip_tasks.append((ps, [ser_box(a0, a1, Iv_lo_iv, Iv_hi_iv)], 15000, min_size_str))
    n_right = 6
    for s in range(n_right):
        a0 = inner_L_hi + (L_hi - inner_L_hi) * s / n_right
        a1 = inner_L_hi + (L_hi - inner_L_hi) * (s + 1) / n_right
        strip_tasks.append((ps, [ser_box(a0, a1, Iv_lo_iv, Iv_hi_iv)], 15000, min_size_str))
    strip_tasks.append((ps, [ser_box(inner_L_lo, inner_L_hi, Iv_lo_iv, inner_I_lo)], 15000, min_size_str))
    strip_tasks.append((ps, [ser_box(inner_L_lo, inner_L_hi, inner_I_hi, Iv_hi_iv)], 15000, min_size_str))

    print(f"Step 3C (v={v_str}) — Adaptive 2D quadtree across {len(strip_tasks)} disjoint strips (min_size={min_size_str}):", flush=True)
    t_c = time.time()
    counts = {"INFEAS_P": 0, "PROFIT_BELOW_B": 0, "INFEAS_SIG": 0, "D_NEG": 0, "OPEN": 0}
    max_D_neg = mp.mpf("-inf")
    worst_box = None
    open_boxes = []
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        for c_loc, maxd_s, wb, osamp in ex.map(_strip_worker, strip_tasks):
            for k in counts:
                counts[k] += c_loc[k]
            md = mp.mpf(maxd_s)
            if md > max_D_neg:
                max_D_neg = md
                worst_box = wb
            if osamp and len(open_boxes) < 10:
                open_boxes.extend(osamp[: 10 - len(open_boxes)])

    dt_c = time.time() - t_c
    print(f"  Completed in {dt_c:.1f}s (total Part 3: {time.time()-t0:.1f}s)")
    print(f"  Leaf counts: {counts}  (total={sum(counts.values())})")
    if worst_box is not None:
        print(f"  max D_ub.b across D_NEG boxes = {fnum(max_D_neg, 10)} < 0")
        print(f"    worst box L0=[{worst_box[0]}, {worst_box[1]}], Iv=[{worst_box[2]}, {worst_box[3]}]")
    status = "CERTIFIED OPEN = 0" if counts["OPEN"] == 0 else f"OPEN = {counts['OPEN']}"
    print(f"  STATUS (v={v_str}): {status}")
    return {
        "v_str": v_str, "L_lo": L_lo, "L_hi": L_hi, "Iv_lo": Iv_lo_iv, "Iv_hi": Iv_hi_iv,
        "min_det_rem": min_det_rem, "h_leaves": h_leaves, "max_HLL": max_HLL, "max_HII": max_HII,
        "min_detH": min_detH, "counts": counts, "max_D_neg": max_D_neg, "worst_box": worst_box,
        "open_boxes": open_boxes, "elapsed": time.time() - t0,
    }


# =============================================================================
# DRIVER: stationary outer margin at v = 0.20
# =============================================================================

M_OUTER_RECORDED = "7.503043057e-9"
RECORDED_COUNTS = {"INFEAS_P": 12, "PROFIT_BELOW_B": 376, "INFEAS_SIG": 0, "D_NEG": 10277, "OPEN": 0}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                  "g4_m_outer_result.json"))
    args = ap.parse_args()
    t0 = time.time()
    print(f"mpmath {mp.__version__}; mpmath.iv at {mp.iv.dps} digits; workers = {args.workers}")
    # The seeds are Newton starting points only; the saddle is certified by the Krawczyk step.
    W20 = setup_and_krawczyk("0.20", alp_guess="0.1210231057633431742338869",
                             kap_guess="11.016490932269799017060156")
    R = certify_global_h2(W20, r0_str="0.001", min_size_str="2e-5", max_workers=args.workers)
    m_outer = -R["max_D_neg"]
    m_s = mp.nstr(m_outer, 10)
    ok = (R["counts"]["OPEN"] == 0 and m_outer > 0
          and R["max_HLL"] < 0 and R["max_HII"] < 0 and R["min_detH"] > 0)
    result = {
        "script": "repro_g4_m_outer.py",
        "mpmath": mp.__version__, "python": sys.version.split()[0], "dps": int(mp.iv.dps),
        "v": "0.20", "r0": "0.001", "min_size": "2e-5", "workers": args.workers,
        "counts": R["counts"], "leaves": sum(R["counts"].values()),
        "hess_leaves": R["h_leaves"],
        "max_HLL": mp.nstr(R["max_HLL"], 12), "max_HII": mp.nstr(R["max_HII"], 12),
        "min_detH": mp.nstr(R["min_detH"], 12),
        "max_D_ub_b": mp.nstr(R["max_D_neg"], 10),
        "worst_box": R["worst_box"],
        "m_outer": m_s,
        "m_outer_recorded": M_OUTER_RECORDED,
        "m_outer_identical_to_recorded": m_s == M_OUTER_RECORDED,
        "counts_identical_to_recorded": R["counts"] == RECORDED_COUNTS,
        "own_pass": bool(ok),
        "runtime_sec": round(time.time() - t0, 3),
    }
    with open(args.out, "w") as fp:
        json.dump(result, fp, indent=2)
    print()
    print(f"m_outer = {m_s}   recorded {M_OUTER_RECORDED}   "
          f"{'IDENTICAL' if result['m_outer_identical_to_recorded'] else 'DIFF'}")
    print(f"leaf counts identical to recorded run: {result['counts_identical_to_recorded']}")
    print(f"own criteria (OPEN = 0, margin > 0, Hessian negative definite): {'PASS' if ok else 'FAIL'}")
    print(f"runtime {result['runtime_sec']}s; wrote {args.out}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
