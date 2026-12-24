#!/usr/bin/env python3
"""
repro_g3_tile_sample.py: regenerate outward-rounded G3 tiles on [9/50, 11/50]
from the formulas, and compare them with the shipped tile records.

Standalone: needs only Python 3 and mpmath (the archive pins mpmath==1.4.1).
No JSON is read to produce a tile. The shipped record
`verification/g3_800_canonical_tiles.jsonl` is opened only afterwards, to
compare field by field, and the comparison is skipped if the file is absent.

What one tile certifies
-----------------------
Calibration: a = 0.3, Sigma = sigma_z = 1, k = 0.05, f = 0.20, tau = 0.10.
Tile V_i = [v_i, v_i + 1/20000], v_i = 9/50 + i/20000, i = 0..799 (exact
rationals; the 800 tiles chain from 9/50 to 11/50 without gap or overlap).

 (0) Globals at 80 digits: v0 is the root of l(u)(1 - sqrt(2k/u)) = f with
     l(u) = sqrt(Sigma - 2 a u), enclosed by a sign change; T = l(v0)/sqrt(2 k v0);
     [L_lo, L_hi] are the two roots of L - a L^2/(T(1-L^2)) = kT + f.
 (1) Saddle tube. With r1, r2 the spectral values of the calibrated sanction and
       p(r1,r2,rhs)  = sqrt(r1) I_{1,0},   E_S = r1^{3/2} I_{2,0},
       I_{m,n} = (1/pi) int exp(-c(1+u^2)) (1+u^2)^{-m} (r1 + r2(1+u^2))^{-(n+1/2)} du,
       c = rhs/(2 r1),
     the saddle (alpha(v), kappa(v)) solves
       F1 = (1 - kappa B(v)) p - B(v) E_S = 0,   F2 = dE_S/dalpha = 0.
     A first-order Taylor-centred 2D Krawczyk operator encloses it for every
     v in V_i:  alpha(v) in alpha_m + alpha'_m (v - v_m) + [-r_alpha, r_alpha],
     likewise kappa, with contraction rho < 1 and strict interior inclusion.
     I_{m,n} is enclosed by the trapezoidal rule with an explicit aliasing bound
     on the strip |Im u| < 0.6 and an explicit Gaussian tail bound.
 (2) Step 3A: enclosure of the admissible I-range from det P_x = 0.
 (3) Step 3B: on the box B_i = (l_v(V_i), I_v0(V_i)) inflated by r_B = 0.0015 the
     Hessian of D_ub in (L, I) is negative definite (adaptive bisection); since
     D_ub and its gradient vanish at (l_v(v), I_v0(v)), D_ub < 0 on B_i minus
     that point.
 (4) Step 3C: on the complement of the same box B_i inside
     [L_lo, L_hi] x [I_lo, I_hi], an adaptive quadtree classifies every leaf as
     infeasible (P_x not positive definite, or sanction covariance infeasible),
     profit below B, or D_ub.b < 0. `max_D_ub_b` is the largest upper endpoint
     over the last class; `OPEN` counts undecided leaves and must be 0.
       D_ub(L, I) = G(L, I) - z_B (p(q1, q2, rhs) - p0),
       G = L - E_x(L, I)/(2T) - J_0(v),   z_B = B(v)/p0.

Settings of the shipped run (defaults here): tile workers at 50 digits, globals
at 80 digits, r_B = 0.0015, min_dv = 1e-6. The record was produced in two batches
with different quadrature exponents (see BATCH_SWITCH_TILE below):

  tiles 0..437     te_comp = 3, te_hess = 4
  tiles 438..799   te_comp = 6, te_hess = 8

te_hess = 8 for the second batch is inferred from recomputation, not taken from a
run log: with te_hess = 4 some second-batch tiles (575 and 750 were observed)
differ from the record in the last digit of min_detH.

The numerical routines below are copied verbatim from the original generators
so an identical mpmath version gives
identical digits.

Usage
-----
  python3 -B repro_g3_tile_sample.py                    # default 11-tile sample (about 50 CPU-minutes)
  python3 -B repro_g3_tile_sample.py --tiles 0,217,799 --workers 3
  python3 -B repro_g3_tile_sample.py --tiles all --workers 6   # all 800: about 63 CPU-hours
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys
sys.dont_write_bytecode = True

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import json
import os
import time
import mpmath as mp

iv = mp.iv


# =============================================================================
# Quadrature, global constants, saddle system
# verbatim from verify_h2_uniform.py
# =============================================================================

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

            tot_err = alias_err + tail_err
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

def polish_seed_at_v(v_mid_mp, G, alp_guess, kap_guess):
    """Point Newton polish at v_mid (seed only, NOT certified!)."""
    pv = derived_params_iv(iv.mpf(v_mid_mp), G)
    B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv = pv["B_iv"], pv["A0_iv"], pv["K2_iv"], pv["alpha0_iv"], pv["s_v2_iv"]
    a_s, k_s = mp.mpf(alp_guess), mp.mpf(kap_guess)
    for _ in range(6):
        (f1, f2), ((j11, j12), (j21, j22)), *_ = saddle_F_and_J_iv(
            iv.mpf(a_s), iv.mpf(k_s), B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True, target_exp=26
        )
        fv1, fv2 = iv_mid(f1), iv_mid(f2)
        m11, m12, m21, m22 = iv_mid(j11), iv_mid(j12), iv_mid(j21), iv_mid(j22)
        det = m11 * m22 - m12 * m21
        da = -(m22 * fv1 - m12 * fv2) / det
        dk = -(-m21 * fv1 + m11 * fv2) / det
        a_s += da
        k_s += dk
        if max(abs(da), abs(dk)) < mp.mpf("1e-22"):
            break
    return a_s, k_s

def _make_P_from_W(W):
    a_iv, d_v_iv, l_v_iv, I_v0_iv = W["a_iv"], W["d_v_iv"], W["l_v_iv"], W["I_v0_iv"]
    s_v2_iv, s_v_iv = W["s_v2_iv"], W["s_v_iv"]
    alp_iv, bet_iv, cp_iv, cm_iv = W["alp_iv"], W["bet_iv"], W["c_plus_iv"], W["c_minus_iv"]
    return {
        "a_iv": a_iv, "d_v_iv": d_v_iv, "l_v_iv": l_v_iv, "I_v0_iv": I_v0_iv,
        "J_0_iv": W["J_0_iv"], "B_iv": W["B_iv"], "T_iv": W["T_iv"],
        "rhs_iv": W["rhs_iv"], "p0_iv": W["p0_iv"], "z_B_iv": W["z_B_iv"],
        "c_r1": cp_iv / (2 * a_iv * bet_iv * s_v_iv),
        "c_r2": cm_iv / (bet_iv * s_v_iv),
        "c_d1": -l_v_iv / (a_iv * s_v2_iv),
        "c_d2": -2 * l_v_iv / s_v2_iv,
        "kb": 2 * bet_iv / s_v_iv,
        "ka": alp_iv / s_v2_iv,
        "kb2": (bet_iv / s_v_iv) ** 2,
    }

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

def interp_seed(v_mid):
    """Smooth piecewise-linear seed interpolation from certified anchors (with extrapolation)."""
    anchors = [
        (mp.mpf("0.18"), mp.mpf("0.0709207507809451"), mp.mpf("22.6444083809367")),
        (mp.mpf("0.19"), mp.mpf("0.093927"), mp.mpf("14.9257")),
        (mp.mpf("0.20"), mp.mpf("0.1210231057633432"), mp.mpf("11.0164909322698")),
        (mp.mpf("0.21"), mp.mpf("0.152790"), mp.mpf("8.6048")),
        (mp.mpf("0.22"), mp.mpf("0.1899341353019033"), mp.mpf("6.9287274829424")),
    ]
    if v_mid <= anchors[0][0]:
        v0, a0, k0 = anchors[0]
        v1, a1, k1 = anchors[1]
    elif v_mid >= anchors[-1][0]:
        v0, a0, k0 = anchors[-2]
        v1, a1, k1 = anchors[-1]
    else:
        for i in range(len(anchors) - 1):
            v0, a0, k0 = anchors[i]
            v1, a1, k1 = anchors[i + 1]
            if v0 <= v_mid <= v1:
                break
    t = (v_mid - v0) / (v1 - v0)
    return a0 + t * (a1 - a0), k0 + t * (k1 - k0)

# =============================================================================
# Tile certificate: Krawczyk tube, Hessian box, complement quadtree
# verbatim from verify_h2_continuum_full.py
# =============================================================================

def iv_mid(x):
    return (mp.mpf(x.a) + mp.mpf(x.b)) / 2 if isinstance(x, iv.mpf) else mp.mpf(x)

def iv_width(x):
    return mp.mpf(x.b) - mp.mpf(x.a)

def iv_sq(x):
    a, b = mp.mpf(x.a), mp.mpf(x.b)
    if a >= 0:
        return iv.mpf([a * a, b * b])
    if b <= 0:
        return iv.mpf([b * b, a * a])
    return iv.mpf([mp.mpf(0), max(a * a, b * b)])

def frac_to_mpf(fr: Fraction) -> mp.mpf:
    return mp.mpf(fr.numerator) / mp.mpf(fr.denominator)

def frac_to_str(fr: Fraction) -> str:
    return f"{fr.numerator}/{fr.denominator}"

def ser_iv(x):
    return (mp.nstr(mp.mpf(x.a), 85), mp.nstr(mp.mpf(x.b), 85))

def deser_iv(pair):
    return iv.mpf([mp.mpf(pair[0]), mp.mpf(pair[1])])

def derived_params_and_deriv_iv(v_iv, G):
    a = G["a_iv"]
    Sig = G["Sig_iv"]
    sz = G["sz_iv"]
    k = G["k_iv"]
    f = G["f_iv"]
    tau = G["tau_iv"]
    T = G["T_iv"]

    l_v = iv.sqrt(Sig - 2 * a * v_iv)
    l_v_d = -a / l_v

    b_v = l_v / (v_iv * sz)
    d_v = a + b_v * l_v / sz
    d_v_d = -Sig / (v_iv * v_iv * sz * sz)

    I_v0 = l_v / (2 * d_v)
    J_0 = l_v * sz - l_v * l_v / (2 * T * v_iv)
    B = J_0 - k * T - f
    B_d = l_v_d * sz - (2 * l_v * l_v_d * v_iv - l_v * l_v) / (2 * T * v_iv * v_iv)

    s_v2 = tau * tau + v_iv - l_v * l_v / (2 * d_v)
    s_v2_d = 1 - (2 * l_v * l_v_d * d_v - l_v * l_v * d_v_d) / (2 * d_v * d_v)
    s_v = iv.sqrt(s_v2)

    num_cg = a - l_v / (2 * T * v_iv * v_iv)
    num_cg_d = -(l_v_d * v_iv - 2 * l_v) / (2 * T * v_iv * v_iv * v_iv)
    c_g = num_cg / d_v
    c_g_d = (num_cg_d * d_v - num_cg * d_v_d) / (d_v * d_v)

    ell0 = 1 / c_g
    ell0_d = -c_g_d / (c_g * c_g)

    A0 = (a / (2 * d_v * d_v)) * ell0 * ell0
    A0_d = (a / 2) * (2 * ell0 * ell0_d * d_v - 2 * ell0 * ell0 * d_v_d) / (d_v * d_v * d_v)

    K2 = d_v / (2 * l_v * l_v)
    K2_d = (d_v_d * l_v - 2 * d_v * l_v_d) / (2 * l_v * l_v * l_v)

    alpha0 = -l_v * ell0 / d_v
    alpha0_d = -((l_v_d * ell0 + l_v * ell0_d) * d_v - l_v * ell0 * d_v_d) / (d_v * d_v)

    return {
        "v_iv": v_iv, "l_v_iv": l_v, "l_v_d": l_v_d,
        "b_v_iv": b_v, "d_v_iv": d_v, "d_v_d": d_v_d,
        "I_v0_iv": I_v0, "J_0_iv": J_0, "B_iv": B, "B_d": B_d,
        "s_v2_iv": s_v2, "s_v2_d": s_v2_d, "s_v_iv": s_v,
        "c_g_iv": c_g, "ell0_iv": ell0, "ell0_d": ell0_d,
        "A0_iv": A0, "A0_d": A0_d, "K2_iv": K2, "K2_d": K2_d,
        "alpha0_iv": alpha0, "alpha0_d": alpha0_d,
    }

def spectral_and_vderiv_iv(alp, alp_d, pv):
    A0, A0_d = pv["A0_iv"], pv["A0_d"]
    K2, K2_d = pv["K2_iv"], pv["K2_d"]
    alpha0, alpha0_d = pv["alpha0_iv"], pv["alpha0_d"]
    s_v2, s_v2_d = pv["s_v2_iv"], pv["s_v2_d"]

    da = alp - alpha0
    da_d = alp_d - alpha0_d

    bet2 = A0 + K2 * da * da
    bet2_d = A0_d + K2_d * da * da + 2 * K2 * da * da_d
    bet = iv.sqrt(bet2)

    U = alp * alp + 4 * s_v2 * bet2
    U_d = 2 * alp * alp_d + 4 * (s_v2_d * bet2 + s_v2 * bet2_d)
    sqU = iv.sqrt(U)
    sqU_d = U_d / (2 * sqU)

    U_a = 2 * alp + 8 * s_v2 * K2 * da
    U_a_d = 2 * alp_d + 8 * (s_v2_d * K2 * da + s_v2 * K2_d * da + s_v2 * K2 * da_d)
    sqU_a = U_a / (2 * sqU)
    sqU_a_d = (U_a_d * sqU - U_a * sqU_d) / (2 * U)

    inv_2sv2 = 1 / (2 * s_v2)
    inv_2sv2_d = -s_v2_d / (2 * s_v2 * s_v2)

    r1 = (alp + sqU) * inv_2sv2
    r2 = (sqU - alp) * inv_2sv2
    r1_d = (alp_d + sqU_d) * inv_2sv2 + (alp + sqU) * inv_2sv2_d
    r2_d = (sqU_d - alp_d) * inv_2sv2 + (sqU - alp) * inv_2sv2_d

    r1_a = (1 + sqU_a) * inv_2sv2
    r2_a = (sqU_a - 1) * inv_2sv2
    r1_a_d = sqU_a_d * inv_2sv2 + (1 + sqU_a) * inv_2sv2_d
    r2_a_d = sqU_a_d * inv_2sv2 + (sqU_a - 1) * inv_2sv2_d

    return {
        "bet": bet, "r1": r1, "r2": r2, "r1_d": r1_d, "r2_d": r2_d,
        "r1_a": r1_a, "r2_a": r2_a, "r1_a_d": r1_a_d, "r2_a_d": r2_a_d,
    }

def eval_F_and_dFdv_iv(alp, kap, alp_d, kap_d, pv, target_exp=20):
    sp = spectral_and_vderiv_iv(alp, alp_d, pv)
    B, B_d = pv["B_iv"], pv["B_d"]
    s_v2, s_v2_d = pv["s_v2_iv"], pv["s_v2_d"]
    r1, r2, r1_d, r2_d = sp["r1"], sp["r2"], sp["r1_d"], sp["r2_d"]
    r1_a, r2_a, r1_a_d, r2_a_d = sp["r1_a"], sp["r2_a"], sp["r1_a_d"], sp["r2_a_d"]

    rhs = 2 * kap + alp / s_v2
    rhs_d = 2 * kap_d + (alp_d * s_v2 - alp * s_v2_d) / (s_v2 * s_v2)
    rhs_a = 1 / s_v2
    rhs_a_d = -s_v2_d / (s_v2 * s_v2)

    d = eval_p_es_derivs_iv(r1, r2, rhs, need_hess=True, target_exp=target_exp)
    p, es = d["p"], d["es"]
    p_d = d["p_r1"] * r1_d + d["p_r2"] * r2_d + d["p_rhs"] * rhs_d
    es_d = d["es_r1"] * r1_d + d["es_r2"] * r2_d + d["es_rhs"] * rhs_d
    es_a = d["es_r1"] * r1_a + d["es_r2"] * r2_a + d["es_rhs"] * rhs_a

    d_esr1_dv = d["es_r1r1"] * r1_d + d["es_r1r2"] * r2_d + d["es_r1rhs"] * rhs_d
    d_esr2_dv = d["es_r1r2"] * r1_d + d["es_r2r2"] * r2_d + d["es_r2rhs"] * rhs_d
    d_esrhs_dv = d["es_r1rhs"] * r1_d + d["es_r2rhs"] * r2_d + d["es_rhsrhs"] * rhs_d
    es_a_d = (
        d_esr1_dv * r1_a + d["es_r1"] * r1_a_d
        + d_esr2_dv * r2_a + d["es_r2"] * r2_a_d
        + d_esrhs_dv * rhs_a + d["es_rhs"] * rhs_a_d
    )

    F1 = (1 - kap * B) * p - B * es
    F1_d = -(kap_d * B + kap * B_d) * p + (1 - kap * B) * p_d - B_d * es - B * es_d
    F2 = es_a
    F2_d = es_a_d
    return (F1, F2), (F1_d, F2_d), d

def krawczyk_taylor_2d(v_lo_mp, v_hi_mp, G, alp_guess, kap_guess, target_exp_J=20):
    """
    First-order Taylor-centered 2D Krawczyk predictor tube over [v_lo_mp, v_hi_mp]:
      alpha(v) in alpha_m + alpha'_m * (v - v_m) + [-r_alpha, r_alpha]
      kappa(v) in kappa_m + kappa'_m * (v - v_m) + [-r_kappa, r_kappa]
    Certifies rho_i = ||I - Y J||_inf < 1 AND K_i(X_i) subset int(X_i).
    """
    v_mid = (v_lo_mp + v_hi_mp) / 2
    h = (v_hi_mp - v_lo_mp) / 2
    dh = iv.mpf([-h, h])
    v_iv = iv.mpf([v_lo_mp, v_hi_mp])

    try:
        a_m, k_m = polish_seed_at_v(v_mid, G, alp_guess, kap_guess)
    except Exception as e:
        return False, f"seed_polish_failed:{e}"

    ma, mk = iv.mpf(a_m), iv.mpf(k_m)
    pv_m = derived_params_and_deriv_iv(iv.mpf(v_mid), G)
    (F01, F02), ((J11, J12), (J21, J22)), *_ = saddle_F_and_J_iv(
        ma, mk, pv_m["B_iv"], pv_m["A0_iv"], pv_m["K2_iv"], pv_m["alpha0_iv"], pv_m["s_v2_iv"],
        need_J=True, target_exp=target_exp_J
    )
    m11, m12, m21, m22 = iv_mid(J11), iv_mid(J12), iv_mid(J21), iv_mid(J22)
    det = m11 * m22 - m12 * m21
    Y11, Y12 = iv.mpf(m22 / det), iv.mpf(-m12 / det)
    Y21, Y22 = iv.mpf(-m21 / det), iv.mpf(m11 / det)

    # Tangent slope (alpha'_m, kappa'_m) = -Y * (dF/dv)(v_m, m)
    try:
        _, (Fv1, Fv2), _ = eval_F_and_dFdv_iv(ma, mk, iv.mpf(0), iv.mpf(0), pv_m, target_exp=target_exp_J)
    except AssertionError as e:
        return False, f"tangent_assert:{e}"
    a_p_mp = -(iv_mid(Y11) * iv_mid(Fv1) + iv_mid(Y12) * iv_mid(Fv2))
    k_p_mp = -(iv_mid(Y21) * iv_mid(Fv1) + iv_mid(Y22) * iv_mid(Fv2))
    a_p = iv.mpf(a_p_mp)
    k_p = iv.mpf(k_p_mp)

    # Exact MVT enclosure of G_v(0) = F_v(a_m + a'_m*(v-v_m), k_m + k'_m*(v-v_m)) over V_i
    pv_v = derived_params_and_deriv_iv(v_iv, G)
    alp_pred_V = ma + a_p * dh
    kap_pred_V = mk + k_p * dh
    try:
        _, (Gd1, Gd2), _ = eval_F_and_dFdv_iv(alp_pred_V, kap_pred_V, a_p, k_p, pv_v, target_exp=target_exp_J)
    except AssertionError as e:
        return False, f"g0_assert:{e}"
    G01 = F01 + Gd1 * dh
    G02 = F02 + Gd2 * dh

    YG1 = Y11 * G01 + Y12 * G02
    YG2 = Y21 * G01 + Y22 * G02

    r_a = max(abs(mp.mpf(YG1.a)), abs(mp.mpf(YG1.b))) * mp.mpf("2.2") + mp.mpf("1e-18")
    r_k = max(abs(mp.mpf(YG2.a)), abs(mp.mpf(YG2.b))) * mp.mpf("2.2") + mp.mpf("1e-18")
    dA = iv.mpf([-r_a, r_a])
    dK = iv.mpf([-r_k, r_k])

    certified = False
    rho_inf = mp.mpf("inf")
    it = 0
    for it in range(1, 5):
        A_tube = alp_pred_V + dA
        K_tube = kap_pred_V + dK
        try:
            _, ((JV11, JV12), (JV21, JV22)), *_ = saddle_F_and_J_iv(
                A_tube, K_tube, pv_v["B_iv"], pv_v["A0_iv"], pv_v["K2_iv"], pv_v["alpha0_iv"], pv_v["s_v2_iv"],
                need_J=True, target_exp=target_exp_J
            )
        except AssertionError as e:
            return False, f"krawczyk_assert:{e}"
        M11 = 1 - (Y11 * JV11 + Y12 * JV21)
        M12 = -(Y11 * JV12 + Y12 * JV22)
        M21 = -(Y21 * JV11 + Y22 * JV21)
        M22 = 1 - (Y21 * JV12 + Y22 * JV22)
        rho_inf = max(mp.mpf(abs(M11).b) + mp.mpf(abs(M12).b), mp.mpf(abs(M21).b) + mp.mpf(abs(M22).b))
        KA = -YG1 + (M11 * dA + M12 * dK)
        KK = -YG2 + (M21 * dA + M22 * dK)
        inside = (
            mp.mpf(KA.a) > mp.mpf(dA.a) and mp.mpf(KA.b) < mp.mpf(dA.b)
            and mp.mpf(KK.a) > mp.mpf(dK.a) and mp.mpf(KK.b) < mp.mpf(dK.b)
            and rho_inf < 1
        )
        if not inside:
            if not certified:
                return False, f"not_inside(rho={mp.nstr(rho_inf, 4)})"
            break
        certified = True
        new_dA = iv.mpf([max(mp.mpf(dA.a), mp.mpf(KA.a)), min(mp.mpf(dA.b), mp.mpf(KA.b))])
        new_dK = iv.mpf([max(mp.mpf(dK.a), mp.mpf(KK.a)), min(mp.mpf(dK.b), mp.mpf(KK.b))])
        if iv_width(new_dA) >= iv_width(dA) * mp.mpf("0.98") and iv_width(new_dK) >= iv_width(dK) * mp.mpf("0.98"):
            dA, dK = new_dA, new_dK
            break
        dA, dK = new_dA, new_dK

    if not certified:
        return False, "not_certified"

    A_tube = alp_pred_V + dA
    K_tube = kap_pred_V + dK
    bet_iv, r1_iv, r2_iv, *_ = spectral_from_alp_iv(
        A_tube, pv_v["A0_iv"], pv_v["K2_iv"], pv_v["alpha0_iv"], pv_v["s_v2_iv"]
    )
    rhs_iv = 2 * K_tube + (r1_iv - r2_iv)
    p0_iv, _ = eval_p_es_monotone_iv(r1_iv, r2_iv, rhs_iv, target_exp=16)
    z_B_iv = pv_v["B_iv"] / p0_iv

    a_iv = G["a_iv"]
    W = {
        **pv_v, "a_iv": a_iv, "T_iv": G["T_iv"],
        "alp_iv": A_tube, "kap_iv": K_tube, "bet_iv": bet_iv,
        "rhs_iv": rhs_iv, "p0_iv": p0_iv, "z_B_iv": z_B_iv,
        "c_plus_iv": a_iv * pv_v["ell0_iv"] / pv_v["d_v_iv"],
        "c_minus_iv": -2 * pv_v["d_v_iv"] * (A_tube / (2 * pv_v["l_v_iv"]) + pv_v["ell0_iv"] / (2 * pv_v["d_v_iv"])),
    }
    return True, {
        "W": W,
        "a_m": a_m, "k_m": k_m, "a_p": a_p_mp, "k_p": k_p_mp,
        "r_a": max(abs(mp.mpf(dA.a)), abs(mp.mpf(dA.b))),
        "r_k": max(abs(mp.mpf(dK.a)), abs(mp.mpf(dK.b))),
        "rho": rho_inf,
        "iters": it,
    }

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

def certify_hess_box_iv(B_L0, B_L1, B_I0, B_I1, P, min_size_s="1e-5", max_leaves=12000, target_exp=8):
    min_size = mp.mpf(min_size_s)
    stack = [(B_L0, B_L1, B_I0, B_I1)]
    leaves = 0
    max_HLL = mp.mpf("-inf")
    max_HII = mp.mpf("-inf")
    min_detH = mp.mpf("inf")

    while stack:
        if leaves >= max_leaves:
            return False, f"hess_max_leaves({leaves})"
        l0, l1, i0, i1 = stack.pop()
        res = eval_hess_D_ub_centered_iv(iv.mpf([l0, l1]), iv.mpf([i0, i1]), P, target_exp=target_exp)
        if res is not None:
            H_LL, H_LI, H_II = res
            detH = H_LL * H_II - H_LI * H_LI
            if H_LL.b < 0 and H_II.b < 0 and detH.a > 0:
                leaves += 1
                max_HLL = max(max_HLL, mp.mpf(H_LL.b))
                max_HII = max(max_HII, mp.mpf(H_II.b))
                min_detH = min(min_detH, mp.mpf(detH.a))
                continue
        if max(l1 - l0, i1 - i0) <= min_size:
            return False, f"hess_min_size_hit"
        if (l1 - l0) >= (i1 - i0):
            m = (l0 + l1) / 2
            stack.append((m, l1, i0, i1))
            stack.append((l0, m, i0, i1))
        else:
            m = (i0 + i1) / 2
            stack.append((l0, l1, m, i1))
            stack.append((l0, l1, i0, m))

    return True, (leaves, max_HLL, max_HII, min_detH)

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

def precompute_tile_mvt(v_lo, v_hi, G, k_res, target_exp=12):
    v_m = (v_lo + v_hi) / 2
    h = (v_hi - v_lo) / 2
    dh = iv.mpf([-h, h])
    v_iv = iv.mpf([v_lo, v_hi])
    a_m, k_m = iv.mpf(k_res["a_m"]), iv.mpf(k_res["k_m"])
    a_p, k_p = iv.mpf(k_res["a_p"]), iv.mpf(k_res["k_p"])
    r_a, r_k = k_res["r_a"], k_res["r_k"]
    dA_r = iv.mpf([-r_a, r_a])
    dK_r = iv.mpf([-r_k, r_k])

    pv_m = derived_params_and_deriv_iv(iv.mpf(v_m), G)
    pv_v = derived_params_and_deriv_iv(v_iv, G)
    A_t = a_m + a_p * dh + dA_r
    K_t = k_m + k_p * dh + dK_r

    sp_m = spectral_and_vderiv_iv(a_m, a_p, pv_m)
    rhs0_m = 2 * k_m + a_m / pv_m["s_v2_iv"]
    p0_m, _ = eval_p_es_monotone_iv(sp_m["r1"], sp_m["r2"], rhs0_m, target_exp=target_exp)
    zB_m = pv_m["B_iv"] / p0_m

    sp_v = spectral_and_vderiv_iv(A_t, a_p, pv_v)
    rhs0_v = 2 * K_t + A_t / pv_v["s_v2_iv"]
    rhs0_dv = 2 * k_p + (a_p * pv_v["s_v2_iv"] - A_t * pv_v["s_v2_d"]) / (pv_v["s_v2_iv"] ** 2)
    _, p0_r1, p0_r2, p0_rhs = eval_p_only_derivs_iv(sp_v["r1"], sp_v["r2"], rhs0_v, target_exp=target_exp)
    p0_dv = p0_r1 * sp_v["r1_d"] + p0_r2 * sp_v["r2_d"] + p0_rhs * rhs0_dv
    _, _, _, r1_a_v, r2_a_v, _, _ = spectral_from_alp_iv(
        A_t, pv_v["A0_iv"], pv_v["K2_iv"], pv_v["alpha0_iv"], pv_v["s_v2_iv"]
    )
    p0_da = p0_r1 * r1_a_v + p0_r2 * r2_a_v + p0_rhs / pv_v["s_v2_iv"]
    p0_dk = 2 * p0_rhs

    p0_mono, _ = eval_p_es_monotone_iv(sp_v["r1"], sp_v["r2"], rhs0_v, target_exp=target_exp)
    zB_v = pv_v["B_iv"] / p0_mono
    zB_dv = (pv_v["B_d"] * p0_mono - pv_v["B_iv"] * p0_dv) / (p0_mono * p0_mono)
    zB_da = -pv_v["B_iv"] * p0_da / (p0_mono * p0_mono)
    zB_dk = -pv_v["B_iv"] * p0_dk / (p0_mono * p0_mono)

    a_iv = G["a_iv"]

    def coefs(pv, alp, alp_d, kap, kap_d):
        d_v, d_v_d = pv["d_v_iv"], pv["d_v_d"]
        l_v, l_v_d = pv["l_v_iv"], pv["l_v_d"]
        I_v0 = pv["I_v0_iv"]
        I_v0_d = (l_v_d * d_v - l_v * d_v_d) / (2 * d_v * d_v)
        s_v2, s_v2_d = pv["s_v2_iv"], pv["s_v2_d"]
        s_v = pv["s_v_iv"]
        s_v_d = s_v2_d / (2 * s_v)
        ell0, ell0_d = pv["ell0_iv"], pv["ell0_d"]
        cp = a_iv * ell0 / d_v
        cp_d = a_iv * (ell0_d * d_v - ell0 * d_v_d) / (d_v * d_v)
        cm = -2 * d_v * (alp / (2 * l_v) + ell0 / (2 * d_v))
        cm_d = -((alp_d * d_v + alp * d_v_d) * l_v - alp * d_v * l_v_d) / (l_v * l_v) - ell0_d
        cm_a = -d_v / l_v
        da = alp - pv["alpha0_iv"]
        da_d = alp_d - pv["alpha0_d"]
        bet2 = pv["A0_iv"] + pv["K2_iv"] * da * da
        bet2_d = pv["A0_d"] + pv["K2_d"] * da * da + 2 * pv["K2_iv"] * da * da_d
        bet = iv.sqrt(bet2)
        bet_d = bet2_d / (2 * bet)
        bet_a = pv["K2_iv"] * da / bet
        bs = bet * s_v
        bs_d = bet_d * s_v + bet * s_v_d
        bs_a = bet_a * s_v
        c_r1 = cp / (2 * a_iv * bs)
        c_r1_d = (cp_d * bs - cp * bs_d) / (2 * a_iv * bs * bs)
        c_r1_a = -cp * bs_a / (2 * a_iv * bs * bs)
        c_r2 = cm / bs
        c_r2_d = (cm_d * bs - cm * bs_d) / (bs * bs)
        c_r2_a = (cm_a * bs - cm * bs_a) / (bs * bs)
        c_d1 = -l_v / (a_iv * s_v2)
        c_d1_d = -(l_v_d * s_v2 - l_v * s_v2_d) / (a_iv * s_v2 * s_v2)
        c_d2 = -2 * l_v / s_v2
        c_d2_d = -2 * (l_v_d * s_v2 - l_v * s_v2_d) / (s_v2 * s_v2)
        kb = 2 * bet / s_v
        kb_d = 2 * (bet_d * s_v - bet * s_v_d) / (s_v * s_v)
        kb_a = 2 * bet_a / s_v
        ka = alp / s_v2
        ka_d = (alp_d * s_v2 - alp * s_v2_d) / (s_v2 * s_v2)
        ka_a = 1 / s_v2
        rhs = 2 * kap + alp / s_v2
        rhs_d = 2 * kap_d + ka_d
        return {
            "a_iv": a_iv, "T_iv": G["T_iv"],
            "d_v": d_v, "d_v_d": d_v_d, "l_v": l_v, "l_v_d": l_v_d,
            "I_v0": I_v0, "I_v0_d": I_v0_d, "J_0": pv["J_0_iv"], "J_0_d": pv["B_d"],
            "c_r1": c_r1, "c_r1_d": c_r1_d, "c_r1_a": c_r1_a,
            "c_r2": c_r2, "c_r2_d": c_r2_d, "c_r2_a": c_r2_a,
            "c_d1": c_d1, "c_d1_d": c_d1_d, "c_d2": c_d2, "c_d2_d": c_d2_d,
            "kb": kb, "kb_d": kb_d, "kb_a": kb_a,
            "ka": ka, "ka_d": ka_d, "ka_a": ka_a,
            "rhs": rhs, "rhs_d": rhs_d, "rhs_a": ka_a, "rhs_k": iv.mpf(2),
        }

    return {
        "v_m": v_m, "h": h, "dh": dh, "dA_r": dA_r, "dK_r": dK_r,
        "p0_m": p0_m, "zB_m": zB_m, "p0_v": p0_mono, "zB_v": zB_v,
        "p0_dv": p0_dv, "zB_dv": zB_dv, "p0_da": p0_da, "zB_da": zB_da,
        "p0_dk": p0_dk, "zB_dk": zB_dk,
        "cm": coefs(pv_m, a_m, a_p, k_m, k_p),
        "cv": coefs(pv_v, A_t, a_p, K_t, k_p),
    }

def eval_D_ub_mvt_v_box(Lb, Ib, M, target_exp=6):
    def _q(c, Lb, Ib):
        dL = Lb - c["l_v"]
        dI = Ib - c["I_v0"]
        r = c["c_r1"] * dL + c["c_r2"] * dI
        dd = 1 + c["c_d1"] * dL + c["c_d2"] * dI
        ds = dd - iv_sq(r)
        if not (dd.a > 0 and ds.a > 0):
            return None
        tr = c["kb"] * r + c["ka"] * dd
        kb2 = c["kb"] * c["kb"] / 4
        U = iv_sq(tr) + 4 * kb2 * ds
        if not (U.a > 0):
            return None
        sqU = iv.sqrt(U)
        q1 = (tr + sqU) / 2
        q2 = (sqU - tr) / 2
        if not (q1.a > 0 and q2.a > 0):
            return None
        return dL, dI, r, dd, ds, tr, kb2, U, sqU, q1, q2

    cm, cv = M["cm"], M["cv"]
    a_iv, T_iv = cm["a_iv"], cm["T_iv"]

    P11m = (1 - iv_sq(Lb)) / (2 * a_iv)
    P12m = (P11m - Lb * Ib) / (a_iv + cm["d_v"])
    P22m = (2 * P12m - iv_sq(Ib)) / (2 * cm["d_v"])
    detPm = P11m * P22m - iv_sq(P12m)
    if not (P11m.a > 0 and P22m.a > 0 and detPm.a > 0):
        return None
    sqm = P11m * Ib - P12m * Lb
    Gm = Lb - ((2 * a_iv * iv_sq(Lb)) / (1 - iv_sq(Lb)) + iv_sq(sqm) / (P11m * detPm)) / (2 * T_iv) - cm["J_0"]

    ad = a_iv + cv["d_v"]
    P11v = (1 - iv_sq(Lb)) / (2 * a_iv)
    P12v = (P11v - Lb * Ib) / ad
    P22v = (2 * P12v - iv_sq(Ib)) / (2 * cv["d_v"])
    detPv = P11v * P22v - iv_sq(P12v)
    if not (P11v.a > 0 and P22v.a > 0 and detPv.a > 0):
        return None
    c1v = (P22v * Lb - P12v * Ib) / detPv
    c2v = (-P12v * Lb + P11v * Ib) / detPv
    P12_dv = -P12v * cv["d_v_d"] / ad
    P22_dv = (2 * P12_dv - 2 * P22v * cv["d_v_d"]) / (2 * cv["d_v"])
    dE_dv = -(2 * P12_dv * c1v * c2v + P22_dv * c2v * c2v)
    Gv_d = -dE_dv / (2 * T_iv) - cv["J_0_d"]

    qm = _q(cm, Lb, Ib)
    qv = _q(cv, Lb, Ib)
    if qm is None or qv is None:
        return None
    _, _, _, _, _, _, _, _, _, q1m, q2m = qm
    dL, dI, r, dd, ds, tr, kb2, U, sqU, q1v, q2v = qv

    pm_enc, _ = eval_p_es_monotone_iv(q1m, q2m, cm["rhs"], target_exp=target_exp)
    D_m = Gm - M["zB_m"] * (pm_enc - M["p0_m"])

    r_d = cv["c_r1_d"] * dL + cv["c_r2_d"] * dI - cv["c_r1"] * cv["l_v_d"] - cv["c_r2"] * cv["I_v0_d"]
    dd_d = cv["c_d1_d"] * dL + cv["c_d2_d"] * dI - cv["c_d1"] * cv["l_v_d"] - cv["c_d2"] * cv["I_v0_d"]
    ds_d = dd_d - 2 * r * r_d
    tr_d = cv["kb_d"] * r + cv["kb"] * r_d + cv["ka_d"] * dd + cv["ka"] * dd_d
    U_d = 2 * tr * tr_d + 2 * cv["kb"] * cv["kb_d"] * ds + 4 * kb2 * ds_d
    sqU_d = U_d / (2 * sqU)
    q1_d = (tr_d + sqU_d) / 2
    q2_d = (sqU_d - tr_d) / 2

    r_a = cv["c_r1_a"] * dL + cv["c_r2_a"] * dI
    ds_a = -2 * r * r_a
    tr_a = cv["kb_a"] * r + cv["kb"] * r_a + cv["ka_a"] * dd
    U_a = 2 * tr * tr_a + 2 * cv["kb"] * cv["kb_a"] * ds + 4 * kb2 * ds_a
    sqU_a = U_a / (2 * sqU)
    q1_a = (tr_a + sqU_a) / 2
    q2_a = (sqU_a - tr_a) / 2

    pv_enc, p_r1, p_r2, p_rhs = eval_p_only_derivs_iv(q1v, q2v, cv["rhs"], target_exp=target_exp)
    dp_dv = p_r1 * q1_d + p_r2 * q2_d + p_rhs * cv["rhs_d"]
    dp_da = p_r1 * q1_a + p_r2 * q2_a + p_rhs * cv["rhs_a"]
    dp_dk = p_rhs * cv["rhs_k"]

    dp_box = pv_enc - M["p0_v"]
    D_dv = Gv_d - M["zB_dv"] * dp_box - M["zB_v"] * (dp_dv - M["p0_dv"])
    D_da = -M["zB_da"] * dp_box - M["zB_v"] * (dp_da - M["p0_da"])
    D_dk = -M["zB_dk"] * dp_box - M["zB_v"] * (dp_dk - M["p0_dk"])

    D_tot = D_m + D_dv * M["dh"] + D_da * M["dA_r"] + D_dk * M["dK_r"]
    return mp.mpf(D_tot.b)

def certify_complement_iv(L_lo, L_hi, Iv_lo, Iv_hi, B_L0, B_L1, B_I0, B_I1, P,
                          min_size_s="1e-5", max_leaves=15000, target_exp=6, mvt_tile=None):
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

    stack = [
        (L_lo, B_L0, Iv_lo, Iv_hi),
        (B_L1, L_hi, Iv_lo, Iv_hi),
        (B_L0, B_L1, Iv_lo, B_I0),
        (B_L0, B_L1, B_I1, Iv_hi),
    ]
    counts = {"INFEAS_P": 0, "PROFIT_BELOW_B": 0, "INFEAS_SIG": 0, "D_NEG": 0, "OPEN": 0}
    max_D_neg = mp.mpf("-inf")
    worst_box = None

    while stack:
        if sum(counts.values()) >= max_leaves:
            counts["OPEN"] += len(stack)
            return False, (counts, max_D_neg, worst_box, "max_leaves")
        l0, l1, i0, i1 = stack.pop()
        if l1 <= l0 or i1 <= i0:
            continue
        Lb = iv.mpf([l0, l1])
        Ib = iv.mpf([i0, i1])

        P11 = (1 - iv_sq(Lb)) / (2 * a_iv)
        P12 = (P11 - Lb * Ib) / (a_iv + d_v_iv)
        P22 = (2 * P12 - iv_sq(Ib)) / (2 * d_v_iv)
        detP = P11 * P22 - iv_sq(P12)
        if P11.b <= 0 or P22.b <= 0 or detP.b <= 0:
            counts["INFEAS_P"] += 1
            continue

        if (Lb - J_0_iv).b < neg_B:
            counts["PROFIT_BELOW_B"] += 1
            continue

        t1 = (2 * a_iv * iv_sq(Lb)) / (1 - iv_sq(Lb))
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
        ds = d_diag - iv_sq(r_off)
        if d_diag.b <= 0 or ds.b <= 0:
            counts["INFEAS_SIG"] += 1
            continue

        if G_ub_hi is not None and ds.a > 0:
            tr = kb * r_off + ka * d_diag
            detQ = -kb2 * ds
            U = iv_sq(tr) - 4 * detQ
            if U.a > 0:
                sqU = iv.sqrt(U)
                q1 = (tr + sqU) / 2
                q2 = (sqU - tr) / 2
                if q1.a > 0 and q2.a > 0:
                    use_mvt_first = (mvt_tile is not None and max(l1 - l0, i1 - i0) <= mp.mpf("0.002"))
                    if not use_mvt_first:
                        q1_a = iv.mpf(q1.a)
                        q2_b = iv.mpf(q2.b)
                        I_val = eval_I_basis_iv(q1_a, q2_b, rhs_b, ms=(1,), ns=(0,), target_exp=target_exp)
                        p_enc = iv.sqrt(q1_a) * I_val[(1, 0)]
                        dp_lo = mp.mpf(p_enc.a) - p0_b
                        z_eff = z_a if dp_lo >= 0 else z_b
                        D_hi = G_ub_hi - z_eff * dp_lo
                        if D_hi < 0:
                            counts["D_NEG"] += 1
                            if D_hi > max_D_neg:
                                max_D_neg = D_hi
                                worst_box = (mp.nstr(l0, 10), mp.nstr(l1, 10), mp.nstr(i0, 10), mp.nstr(i1, 10))
                            continue

                    # Tight MVT-in-(v, delta_a, delta_k) bound near B_i
                    if mvt_tile is not None and max(l1 - l0, i1 - i0) <= mp.mpf("0.002"):
                        D_hi_mv = eval_D_ub_mvt_v_box(Lb, Ib, mvt_tile, target_exp=target_exp)
                        if D_hi_mv is not None and D_hi_mv < 0:
                            counts["D_NEG"] += 1
                            if D_hi_mv > max_D_neg:
                                max_D_neg = D_hi_mv
                                worst_box = (mp.nstr(l0, 10), mp.nstr(l1, 10), mp.nstr(i0, 10), mp.nstr(i1, 10))
                            continue

        if max(l1 - l0, i1 - i0) <= min_size:
            counts["OPEN"] += 1
            return False, (counts, max_D_neg, worst_box, "min_size_open")

        if (l1 - l0) >= (i1 - i0):
            m = (l0 + l1) / 2
            stack.append((m, l1, i0, i1))
            stack.append((l0, m, i0, i1))
        else:
            m = (i0 + i1) / 2
            stack.append((l0, l1, m, i1))
            stack.append((l0, l1, i0, m))

    return True, (counts, max_D_neg, worst_box, "OK")

def certify_chunk_worker(args):
    v_lo_str, v_hi_str, G_ser, r_B_str, min_dv_str, target_exp_hess, target_exp_comp = args
    mp.mp.dps = 50
    mp.iv.dps = 50
    G = {k: (deser_iv(v) if isinstance(v, tuple) else mp.mpf(v)) for k, v in G_ser.items()}
    L_lo, L_hi = G["L_lo"], G["L_hi"]
    r_B = mp.mpf(r_B_str)
    min_dv = mp.mpf(min_dv_str)

    f_lo = Fraction(v_lo_str)
    f_hi = Fraction(v_hi_str)
    stack = [(f_lo, f_hi)]
    certified = []
    failed = []

    while stack:
        a_f, b_f = stack.pop()
        a_mp, b_mp = frac_to_mpf(a_f), frac_to_mpf(b_f)
        dv_mp = b_mp - a_mp
        t0 = time.time()

        ag, kg = interp_seed((a_mp + b_mp) / 2)
        ok_k, k_res = krawczyk_taylor_2d(a_mp, b_mp, G, ag, kg, target_exp_J=20)
        if not ok_k:
            if dv_mp / 2 >= min_dv:
                m_f = (a_f + b_f) / 2
                stack.append((m_f, b_f))
                stack.append((a_f, m_f))
                continue
            failed.append({"v_lo": frac_to_str(a_f), "v_hi": frac_to_str(b_f), "reason": f"KRAWCZYK:{k_res}"})
            continue

        W = k_res["W"]
        P = _make_P_from_W(W)

        # Step 3A
        try:
            Iv_lo, Iv_hi, min_det_rem = enclose_Iv_bounds_iv(L_lo, L_hi, W["a_iv"], W["d_v_iv"], M=256)
        except AssertionError as e:
            if dv_mp / 2 >= min_dv:
                m_f = (a_f + b_f) / 2
                stack.append((m_f, b_f))
                stack.append((a_f, m_f))
                continue
            failed.append({"v_lo": frac_to_str(a_f), "v_hi": frac_to_str(b_f), "reason": f"STEP3A:{e}"})
            continue

        lv_a, lv_b = mp.mpf(W["l_v_iv"].a), mp.mpf(W["l_v_iv"].b)
        iv_a, iv_b = mp.mpf(W["I_v0_iv"].a), mp.mpf(W["I_v0_iv"].b)
        B_L0 = max(L_lo, lv_a - r_B)
        B_L1 = min(L_hi, lv_b + r_B)
        B_I0 = max(Iv_lo, iv_a - r_B)
        B_I1 = min(Iv_hi, iv_b + r_B)

        # Step 3B on B_i
        ok_h, h_res = certify_hess_box_iv(
            B_L0, B_L1, B_I0, B_I1, P,
            min_size_s="1e-5", max_leaves=10000, target_exp=target_exp_hess
        )
        if not ok_h:
            if dv_mp / 2 >= min_dv:
                m_f = (a_f + b_f) / 2
                stack.append((m_f, b_f))
                stack.append((a_f, m_f))
                continue
            failed.append({"v_lo": frac_to_str(a_f), "v_hi": frac_to_str(b_f), "reason": f"STEP3B:{h_res}"})
            continue
        h_leaves, max_HLL, max_HII, min_detH = h_res

        # Step 3C on exact complement outside IDENTICAL box B_i (with MVT-in-(v,da,dk))
        mvt_tile = precompute_tile_mvt(a_mp, b_mp, G, k_res, target_exp=12)
        ok_c, (counts, max_D_neg, worst_box, c_rsn) = certify_complement_iv(
            L_lo, L_hi, Iv_lo, Iv_hi, B_L0, B_L1, B_I0, B_I1, P,
            min_size_s="1e-5", max_leaves=15000, target_exp=target_exp_comp, mvt_tile=mvt_tile
        )
        if not ok_c:
            if dv_mp / 2 >= min_dv:
                m_f = (a_f + b_f) / 2
                stack.append((m_f, b_f))
                stack.append((a_f, m_f))
                continue
            failed.append({
                "v_lo": frac_to_str(a_f), "v_hi": frac_to_str(b_f),
                "reason": f"STEP3C:{c_rsn},counts={counts},maxD={mp.nstr(max_D_neg, 6)}"
            })
            continue

        certified.append({
            "v_lo_frac": frac_to_str(a_f),
            "v_hi_frac": frac_to_str(b_f),
            "v_lo": mp.nstr(a_mp, 20),
            "v_hi": mp.nstr(b_mp, 20),
            "dv": mp.nstr(dv_mp, 8),
            "rho": mp.nstr(k_res["rho"], 8),
            "interior_inclusion": True,
            "krawczyk_iters": k_res["iters"],
            "alpha_m": mp.nstr(k_res["a_m"], 16),
            "alpha_p": mp.nstr(k_res["a_p"], 10),
            "r_alpha": mp.nstr(k_res["r_a"], 6),
            "kappa_m": mp.nstr(k_res["k_m"], 16),
            "kappa_p": mp.nstr(k_res["k_p"], 10),
            "r_kappa": mp.nstr(k_res["r_k"], 6),
            "min_det_rem": mp.nstr(min_det_rem, 8),
            "r_hess": r_B_str,
            "r_comp": r_B_str,
            "annulus_area": "0",
            "B_i": {
                "L0": mp.nstr(B_L0, 14), "L1": mp.nstr(B_L1, 14),
                "I0": mp.nstr(B_I0, 14), "I1": mp.nstr(B_I1, 14),
            },
            "h_leaves": h_leaves,
            "max_HLL": mp.nstr(max_HLL, 8),
            "max_HII": mp.nstr(max_HII, 8),
            "min_detH": mp.nstr(min_detH, 8),
            "c_counts": counts,
            "OPEN": counts["OPEN"],
            "max_D_ub_b": mp.nstr(max_D_neg, 10),
            "elapsed_s": round(time.time() - t0, 3),
        })

    return certified, failed


# =============================================================================
# DRIVER: sample tiles, independent pass criteria, comparison with the record
# =============================================================================

V_START = Fraction(9, 50)
V_END = Fraction(11, 50)
N_TILES = 800
DV = (V_END - V_START) / N_TILES  # 1/20000
DEFAULT_TILES = "0,217,400,438,480,540,582,600,651,700,799"  # worst tile (217) and one or more per source shard
# The shipped record was produced in two batches with different quadrature exponents:
# tiles 0..437 with te_comp = 3 and te_hess = 4, tiles 438..799 with te_comp = 6 and
# te_hess = 8. te_comp changes the width of the complement quadrature error term (last
# digits of max_D_ub_b); te_hess does the same for the Hessian fields (min_detH).
# te_hess = 8 for the second batch is inferred from recomputation, not logged.
BATCH_SWITCH_TILE = 438


def te_comp_for_tile(i, arg):
    if arg == "auto":
        return 3 if i < BATCH_SWITCH_TILE else 6
    return int(arg)


def te_hess_for_tile(i, arg):
    if arg == "auto":
        return 4 if i < BATCH_SWITCH_TILE else 8
    return int(arg)
DEFAULT_RECORD = "verification/g3_800_canonical_tiles.jsonl"
TIMING_FIELDS = ("elapsed_s",)


def tile_endpoints(i):
    return V_START + DV * i, V_START + DV * (i + 1)


def tile_passes(rec):
    """Pass criteria evaluated on the freshly generated tile only."""
    c = rec["c_counts"]
    return (
        rec["interior_inclusion"] is True
        and mp.mpf(rec["rho"]) < 1
        and mp.mpf(rec["min_det_rem"]) > 0
        and mp.mpf(rec["max_HLL"]) < 0
        and mp.mpf(rec["max_HII"]) < 0
        and mp.mpf(rec["min_detH"]) > 0
        and rec["OPEN"] == 0 and c["OPEN"] == 0
        and c["D_NEG"] > 0
        and mp.mpf(rec["max_D_ub_b"]) < 0
        and rec["r_hess"] == rec["r_comp"] and rec["annulus_area"] == "0"
    )


def load_record(path):
    if not path or not os.path.exists(path):
        return None
    out = {}
    with open(path) as fp:
        for line in fp:
            line = line.strip()
            if line:
                r = json.loads(line)
                out[(r["chunk_lo"], r["chunk_hi"])] = r
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tiles", default=DEFAULT_TILES,
                    help="comma-separated tile indices 0..799, or 'all'")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--r-B", default="0.0015")
    ap.add_argument("--min-dv", default="1e-6")
    ap.add_argument("--te-hess", default="auto",
                    help="Hessian quadrature exponent; 'auto' = 4 for tiles 0..437, 8 for 438..799")
    ap.add_argument("--te-comp", default="auto",
                    help="complement quadrature exponent; 'auto' = 3 for tiles 0..437, 6 for 438..799 (as shipped)")
    ap.add_argument("--record", default=DEFAULT_RECORD,
                    help="shipped tile records to compare with (skipped if absent)")
    ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                  "g3_tile_sample_result.json"))
    args = ap.parse_args()

    idx = list(range(N_TILES)) if args.tiles == "all" else sorted({int(s) for s in args.tiles.split(",")})
    assert all(0 <= i < N_TILES for i in idx)

    t0 = time.time()
    mp.mp.dps = 80
    mp.iv.dps = 80
    G = setup_globals()
    G_ser = {k: (ser_iv(v) if isinstance(v, iv.mpf) else mp.nstr(v, 85)) for k, v in G.items()}
    t_glob = time.time() - t0
    print(f"mpmath {mp.__version__}; globals at 80 digits in {t_glob:.2f}s")
    print(f"  v0 in [{mp.nstr(mp.mpf(G['v0_iv'].a), 25)}, {mp.nstr(mp.mpf(G['v0_iv'].b), 25)}]")
    print(f"  T  in [{mp.nstr(mp.mpf(G['T_iv'].a), 25)}, {mp.nstr(mp.mpf(G['T_iv'].b), 25)}]")
    print(f"  L  in [{mp.nstr(G['L_lo'], 20)}, {mp.nstr(G['L_hi'], 20)}]")

    tasks = {}
    for i in idx:
        a_f, b_f = tile_endpoints(i)
        tasks[i] = (frac_to_str(a_f), frac_to_str(b_f), G_ser, args.r_B, args.min_dv, te_hess_for_tile(i, args.te_hess),
                    te_comp_for_tile(i, args.te_comp))

    shipped = load_record(args.record)
    print(f"record: {args.record if shipped is not None else 'ABSENT (comparison skipped)'}")
    print(f"generating {len(idx)} tile(s) with {args.workers} worker(s), 50 digits, r_B={args.r_B}, "
          f"te_hess={args.te_hess}, te_comp={args.te_comp}", flush=True)

    results = {}
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(certify_chunk_worker, t): i for i, t in tasks.items()}
        for fut in as_completed(futs):
            i = futs[fut]
            cert, fail = fut.result()
            results[i] = (cert, fail)
            print(f"  tile {i:3d} done: cert={len(cert)} fail={len(fail)} "
                  f"({sum(c['elapsed_s'] for c in cert):.1f}s)", flush=True)

    rows = []
    all_pass = True
    all_match = True if shipped is not None else None
    print()
    print(f"{'tile':>4} {'[v_lo, v_hi]':<22} {'max_D_ub_b':>17} {'OPEN':>4} {'own':>5} {'vs record':>10}  {'sec':>7}")
    for i in idx:
        a_s, b_s = tasks[i][0], tasks[i][1]
        cert, fail = results[i]
        # A canonical tile is one certificate covering exactly [v_lo, v_hi] (no bisection, no failure).
        single = (len(cert) == 1 and not fail
                  and cert[0]["v_lo_frac"] == a_s and cert[0]["v_hi_frac"] == b_s)
        own = single and tile_passes(cert[0])
        all_pass = all_pass and own
        row = {"tile": i, "v_lo_frac": a_s, "v_hi_frac": b_s, "te_comp": tasks[i][6], "te_hess": tasks[i][5], "own_pass": bool(own),
               "generated": cert, "failed": fail}
        cmp_s = "n/a"
        if shipped is not None:
            ref = shipped.get((a_s, b_s))
            diffs = None
            if ref is None or len(ref["cert"]) != 1 or not single:
                diffs = ["<structure>"]
            else:
                g, r = cert[0], ref["cert"][0]
                diffs = sorted(k for k in set(g) | set(r)
                               if k not in TIMING_FIELDS and g.get(k) != r.get(k))
                row["record_source_shard"] = ref.get("source_shard")
                row["record_elapsed_s"] = r.get("elapsed_s")
                row["record_max_D_ub_b"] = r.get("max_D_ub_b")
            row["differing_fields"] = diffs
            row["record_match"] = (diffs == [])
            all_match = all_match and row["record_match"]
            cmp_s = "IDENTICAL" if diffs == [] else "DIFF:" + ",".join(diffs)
        md = cert[0]["max_D_ub_b"] if cert else "-"
        op = cert[0]["OPEN"] if cert else "-"
        sec = sum(c["elapsed_s"] for c in cert)
        row["elapsed_s"] = sec
        rows.append(row)
        print(f"{i:>4} [{a_s}, {b_s}]".ljust(28) + f"{md:>17} {op!s:>4} {'PASS' if own else 'FAIL':>5} {cmp_s:>10}  {sec:7.1f}")

    wall = time.time() - t0
    summary = {
        "script": "repro_g3_tile_sample.py",
        "mpmath": mp.__version__,
        "python": sys.version.split()[0],
        "dps_globals": 80, "dps_tiles": 50,
        "r_B": args.r_B, "te_hess": args.te_hess, "te_comp": args.te_comp, "min_dv": args.min_dv,
        "tiles": idx, "workers": args.workers,
        "own_pass_all": bool(all_pass),
        "record": args.record if shipped is not None else None,
        "record_match_all": all_match,
        "max_D_ub_b_over_sample": mp.nstr(max(mp.mpf(r["generated"][0]["max_D_ub_b"])
                                              for r in rows if r["generated"]), 10) if any(r["generated"] for r in rows) else None,
        "cpu_seconds_tiles": round(sum(r["elapsed_s"] for r in rows), 3),
        "wall_seconds": round(wall, 3),
        "rows": rows,
    }
    with open(args.out, "w") as fp:
        json.dump(summary, fp, indent=2)
    print()
    print(f"own criteria (all sampled tiles): {'PASS' if all_pass else 'FAIL'}")
    if shipped is not None:
        print(f"non-timing fields identical to shipped record: {'YES' if all_match else 'NO'}")
    print(f"tile CPU {summary['cpu_seconds_tiles']}s, wall {summary['wall_seconds']}s; wrote {args.out}")
    sys.exit(0 if all_pass and all_match is not False else 1)


if __name__ == "__main__":
    main()
