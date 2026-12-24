#!/usr/bin/env python3
"""
Separation of hidden and observable entry in the Poisson pool: certificate for
z in [0.97227, 1] on 1387 contiguous cells (step 0.00002), and the weaker bound
(Theorem A, elementary integrals) on [0.97573, 1].

Method (outward-rounded mpmath.iv at 50 digits):
  * complementary error function enclosed by the alternating Maclaurin series with
    the Leibniz remainder below a switch point and by the enveloping asymptotic
    series above it;
  * the small-mass branch of the tail term carries a proved remainder
    (h(m) = -m ln m is increasing on [0, 1/e]).

The witness (deviation and multipliers) is found in floating point by
poisson_witness.py (needs numpy and scipy) and then certified here.

Run: python3 -B verify_poisson_separation.py      (about 3 to 5 minutes)
"""

import sys
if not __debug__: raise SystemExit("run without -O: the tests are assert statements")
sys.dont_write_bytecode = True
import os
import importlib.util
import math
import time
from decimal import Decimal
import mpmath as mp
from mpmath.libmp import mpf_pos, mpf_cmp, fzero, round_floor, round_ceiling
import numpy as np

mp.mp.dps = 50
mp.iv.dps = 50

# Track erfc branch usage for full transparency in verification output
ERFC_BRANCH_STATS = {
    "zero": 0,
    "power_series": 0,
    "asymptotic": 0,
    "negative_sym": 0,
}

# Threshold for explicit proved tiny-tail upper bound (must satisfy 0 < eps < 1/e)
TINY_M_EPS_STR = "1e-290"


# ---------------------------------------------------------------------------
# Section 0: 100% Proved mpmath.iv erfc enclosure
# ---------------------------------------------------------------------------

def _raw_to_iv_point_enclosure(t_raw, target_prec):
    """Wrap a raw mpmath mpf tuple into an outward-rounded iv.mpf at current iv.dps."""
    lo = mpf_pos(t_raw, target_prec, round_floor)
    hi = mpf_pos(t_raw, target_prec, round_ceiling)
    return mp.iv.mpf((lo, hi))


def _iv_erfc_point_nonneg(t_raw, target_dps):
    """
    100% mathematically proved mpmath.iv enclosure of erfc(t) for an exact
    nonnegative binary float t_raw >= 0, returned as a raw (lo_raw, hi_raw)
    pair outward-rounded to target_dps.

    NO ordinary mp.erfc calls. NO heuristic padding.
    """
    assert mpf_cmp(t_raw, fzero) >= 0, "Expected nonnegative input"

    # Exact case: erfc(0) = 1
    if mpf_cmp(t_raw, fzero) == 0:
        ERFC_BRANCH_STATS["zero"] += 1
        old_iv_dps = mp.iv.dps
        mp.iv.dps = target_dps
        one_mpi = mp.iv.mpf(1)._mpi_
        mp.iv.dps = old_iv_dps
        return one_mpi

    old_iv_dps = mp.iv.dps
    old_iv_prec = mp.iv.prec
    old_mp_dps = mp.mp.dps

    # Inspect approximate magnitude of t for branch & adaptive work_dps selection
    # (branch choice affects ONLY tightness/speed, NEVER soundness ; both branches
    #  carry unconditionally proved mathematical remainder bounds!)
    mp.mp.dps = 40
    t_approx = mp.mpf(t_raw)
    t_sq_approx = float(t_approx * t_approx) if t_approx < mp.mpf("1e6") else 1e12
    # Asymptotic optimal truncation achieves relative error <= ~exp(-t^2).
    # Switch when exp(-t^2) < 10^{-(target_dps + 5)}.
    T_asymp = math.sqrt((target_dps + 5.0) * math.log(10.0))

    # Extract raw bit length so conversion never loses input bits
    t_man_bits = t_raw[1].bit_length() if len(t_raw) >= 2 and t_raw[1] else 0

    if t_approx >= mp.mpf(T_asymp):
        # -------------------------------------------------------------------
        # Branch B: Strictly enveloping asymptotic series for erfc(t), t > 0
        #   erfc(t) = pref * (sum_{k=0}^{K-1} (-1)^k * (2k-1)!!/(2t^2)^k + R_K)
        #   where pref = exp(-t^2) / (t * sqrt(pi)), and by repeated IBP:
        #     R_K = (-1)^K * (2K-1)!! / (2^{K-1} sqrt(pi)) * int_t^inf u^{-2K} e^{-u^2} du
        #   Hence sgn(R_K) = (-1)^K and 0 < |R_K| <= (2K-1)!!/(2t^2)^K.
        # -------------------------------------------------------------------
        ERFC_BRANCH_STATS["asymptotic"] += 1
        work_dps = max(target_dps + 40, 120)
        mp.iv.dps = work_dps
        if mp.iv.prec < t_man_bits + 32:
            mp.iv.prec = t_man_bits + 32
        work_prec = mp.iv.prec
        iv = mp.iv

        t_iv = _raw_to_iv_point_enclosure(t_raw, work_prec)
        t2_iv = t_iv * t_iv
        # Choose K = floor(t^2) (capped only for astronomical t where K=200 already beats dps by orders of magnitude)
        t2_floor = int(mp.floor(mp.mpf(t2_iv._mpi_[0])))
        K = max(0, min(t2_floor, max(250, 4 * target_dps)))

        pref = iv.exp(-t2_iv) / (t_iv * iv.sqrt(iv.pi))
        inv_2t2 = 1 / (2 * t2_iv)

        sum_iv = iv.mpf(0)
        fact_iv = iv.mpf(1)  # equals (2k-1)!! / (2t^2)^k
        for k in range(K):
            if k % 2 == 0:
                sum_iv += fact_iv
            else:
                sum_iv -= fact_iv
            fact_iv = fact_iv * (2 * k + 1) * inv_2t2

        # After loop, fact_iv encloses (2K-1)!! / (2t^2)^K >= |R_K| > 0
        if K % 2 == 0:
            # 0 < R_K <= fact_iv
            total_lo = sum_iv._mpi_[0]
            total_hi = (sum_iv + fact_iv)._mpi_[1]
        else:
            # -fact_iv <= R_K < 0
            total_lo = (sum_iv - fact_iv)._mpi_[0]
            total_hi = sum_iv._mpi_[1]

        res_iv = pref * iv.mpf((total_lo, total_hi))
    else:
        # -------------------------------------------------------------------
        # Branch A: Alternating Maclaurin power series for erf(t), t > 0
        #   erf(t) = (2/sqrt(pi)) * sum_{n=0}^{inf} (-1)^n * a_n(t)
        #   where a_n(t) = t^{2n+1} / (n! (2n+1)) > 0.
        #   Ratio: a_{n+1}/a_n = t^2 (2n+1) / ((n+1)(2n+3)) < t^2 / (n+1).
        #   Therefore for all n >= ceil(t^2), a_{n+1} < a_n strictly, and a_n -> 0.
        #   By Leibniz's alternating series theorem:
        #     N even => R_N in [0, a_N],  N odd => R_N in [-a_N, 0].
        # -------------------------------------------------------------------
        ERFC_BRANCH_STATS["power_series"] += 1
        # Worst-case cancellation in 1 - (2/sqrt(pi)) * sum is ~ 2*t^2 / ln(10) digits
        cancel_digits = int(math.ceil(2.0 * t_sq_approx / math.log(10.0))) + 40
        work_dps = max(target_dps + cancel_digits, 120)
        mp.iv.dps = work_dps
        if mp.iv.prec < t_man_bits + 32:
            mp.iv.prec = t_man_bits + 32
        work_prec = mp.iv.prec
        iv = mp.iv

        t_iv = _raw_to_iv_point_enclosure(t_raw, work_prec)
        t2_iv = t_iv * t_iv
        t2_hi_val = mp.mpf(t2_iv._mpi_[1])
        n_min = int(math.ceil(t2_hi_val)) + 1

        # Target absolute remainder bound so erfc(t) has full target_dps relative precision
        tol_iv = iv.exp(-t2_iv) * (iv.mpf(10) ** (-(target_dps + 15)))
        tol_raw = tol_iv._mpi_[0]

        sum_iv = iv.mpf(0)
        p_iv = t_iv  # tracks t^{2n+1} / n!
        n = 0
        while True:
            term_iv = p_iv / (2 * n + 1)  # encloses a_n(t) > 0
            # Check stopping criterion BEFORE adding term n (so term_iv bounds |R_n|)
            if n >= n_min and mpf_cmp(term_iv._mpi_[1], tol_raw) <= 0:
                if n % 2 == 0:
                    # 0 <= R_n <= a_n
                    total_lo = sum_iv._mpi_[0]
                    total_hi = (sum_iv + term_iv)._mpi_[1]
                else:
                    # -a_n <= R_n <= 0
                    total_lo = (sum_iv - term_iv)._mpi_[0]
                    total_hi = sum_iv._mpi_[1]
                break
            if n % 2 == 0:
                sum_iv += term_iv
            else:
                sum_iv -= term_iv
            n += 1
            p_iv = p_iv * t2_iv / n

        erf_iv = (iv.mpf(2) / iv.sqrt(iv.pi)) * iv.mpf((total_lo, total_hi))
        res_iv = iv.mpf(1) - erf_iv

    # Outward-round endpoints to caller's target precision and clamp to proved range [0, 2]
    mp.iv.dps = target_dps
    out_prec = mp.iv.prec
    lo_raw = mpf_pos(res_iv._mpi_[0], out_prec, round_floor)
    hi_raw = mpf_pos(res_iv._mpi_[1], out_prec, round_ceiling)
    if mpf_cmp(lo_raw, fzero) < 0:
        lo_raw = fzero
    two_raw = mp.iv.mpf(2)._mpi_[1]
    if mpf_cmp(hi_raw, two_raw) > 0:
        hi_raw = two_raw

    # Restore caller state
    mp.mp.dps = old_mp_dps
    mp.iv.dps = old_iv_dps
    mp.iv.prec = old_iv_prec
    return (lo_raw, hi_raw)


def _iv_erfc_point(t_raw, target_dps):
    """Proved enclosure of erfc(t_raw) for any signed exact binary float t_raw."""
    if mpf_cmp(t_raw, fzero) >= 0:
        return _iv_erfc_point_nonneg(t_raw, target_dps)
    ERFC_BRANCH_STATS["negative_sym"] += 1
    # Exact negation of mpmath raw tuple (sign bit flipped, zero rounding error)
    s, man, exp, bc = t_raw
    abs_raw = (1 - s, man, exp, bc) if man else fzero
    pos_mpi = _iv_erfc_point_nonneg(abs_raw, target_dps)
    old_iv_dps = mp.iv.dps
    mp.iv.dps = target_dps
    # erfc(-|t|) = 2 - erfc(|t|) with outward interval subtraction
    res = mp.iv.mpf(2) - mp.iv.mpf(pos_mpi)
    mp.iv.dps = old_iv_dps
    return res._mpi_


def iv_erfc_safe(x):
    """
    100% mathematically proved mpmath.iv enclosure of erfc(x) on interval x.
    Uses strict monotonicity of erfc on R (erfc is strictly decreasing):
      erfc([x_lo, x_hi]) subset [erfc_lo(x_hi), erfc_hi(x_lo)].
    Evaluated at target_dps = max(current mp.iv.dps, 50) using ONLY proved
    mpmath.iv alternating power series / asymptotic series with exact
    remainder bounds, then outward-rounded back to caller's mp.iv.dps.
    ZERO calls to mp.erfc. ZERO heuristic padding.
    """
    iv = mp.iv
    old_iv_dps = mp.iv.dps
    old_iv_prec = mp.iv.prec
    target_dps = max(old_iv_dps, 50)

    x_lo_raw, x_hi_raw = x._mpi_
    lo_mpi = _iv_erfc_point(x_hi_raw, target_dps)
    hi_mpi = _iv_erfc_point(x_lo_raw, target_dps)

    # Outward-round to caller's exact mp.iv.prec
    lo_out = mpf_pos(lo_mpi[0], old_iv_prec, round_floor)
    hi_out = mpf_pos(hi_mpi[1], old_iv_prec, round_ceiling)
    if mpf_cmp(lo_out, fzero) < 0:
        lo_out = fzero
    mp.iv.dps = old_iv_dps
    mp.iv.prec = old_iv_prec
    return iv.mpf((lo_out, hi_out))


def iv_selftest_erfc():
    """
    Exhaustive verification of proved iv_erfc_safe across 65 points spanning
    [-15, 15] plus 8 non-degenerate intervals (including crossing 0 and T_asymp),
    checked strictly against mp.mp.dps = 150 reference at both iv.dps = 50 and 80.
    """
    # 65 exact decimal points spanning [-15, 15]
    pts = [
        "-15", "-14.5", "-14", "-13.5", "-13", "-12.5", "-12", "-11.5", "-11",
        "-10.5", "-10", "-9.5", "-9", "-8.5", "-8", "-7.5", "-7", "-6.5", "-6",
        "-5.5", "-5", "-4.5", "-4", "-3.5", "-3", "-2.5", "-2", "-1.5", "-1",
        "-0.5", "-0.25", "-0.01", "0",
        "0.01", "0.25", "0.5", "0.75", "1", "1.5", "2", "2.5", "3", "3.5",
        "4", "4.5", "5", "5.5", "6", "6.5", "7", "7.5", "8", "8.5", "9", "9.5",
        "10", "10.5", "11", "11.5", "12", "12.5", "13", "13.5", "14", "14.5", "15",
    ]
    assert len(pts) >= 65

    intervals = [
        ("-15", "-14.9"),
        ("-12.5", "-11.0"),
        ("-5.1", "-4.9"),
        ("-0.5", "0.5"),
        ("0", "1.25"),
        ("4.5", "6.0"),
        ("10.5", "12.5"),
        ("13.0", "15.0"),
    ]

    summary = {}
    for dps_test in (50, 80):
        old_mp_dps = mp.mp.dps
        old_iv_dps = mp.iv.dps
        mp.iv.dps = dps_test
        mp.mp.dps = 150
        max_rel_width = mp.mpf(0)
        for k in ERFC_BRANCH_STATS:
            ERFC_BRANCH_STATS[k] = 0

        for xv in pts:
            mp.iv.dps = dps_test
            xi = mp.iv.mpf(xv)
            enc = iv_erfc_safe(xi)
            mp.mp.dps = 150
            ref = mp.erfc(mp.mpf(xv))
            enc_lo = mp.mpf(enc._mpi_[0])
            enc_hi = mp.mpf(enc._mpi_[1])
            assert enc_lo <= ref <= enc_hi, (
                f"erfc enclosure FAILED at dps={dps_test}, x={xv}: [{enc_lo}, {enc_hi}] vs {ref}"
            )
            if ref > 0:
                rel_w = (enc_hi - enc_lo) / ref
                if rel_w > max_rel_width:
                    max_rel_width = rel_w

        # Also check non-degenerate intervals
        for a_s, b_s in intervals:
            mp.iv.dps = dps_test
            xi = mp.iv.mpf([a_s, b_s])
            enc = iv_erfc_safe(xi)
            mp.mp.dps = 150
            ref_lo = mp.erfc(mp.mpf(b_s))
            ref_mid = mp.erfc((mp.mpf(a_s) + mp.mpf(b_s)) / 2)
            ref_hi = mp.erfc(mp.mpf(a_s))
            enc_lo = mp.mpf(enc._mpi_[0])
            enc_hi = mp.mpf(enc._mpi_[1])
            assert enc_lo <= ref_lo <= ref_mid <= ref_hi <= enc_hi, (
                f"erfc interval enclosure FAILED at dps={dps_test}, [{a_s}, {b_s}]"
            )

        summary[dps_test] = (
            len(pts),
            len(intervals),
            max_rel_width,
            dict(ERFC_BRANCH_STATS),
        )
        mp.mp.dps = old_mp_dps
        mp.iv.dps = old_iv_dps
    return summary


# ---------------------------------------------------------------------------
# Strict outward-rounded floor/ceil decimal formatting & Law III helpers
# ---------------------------------------------------------------------------

def fmt_floor_dec(x_mpf, decimals):
    """Strictly downward-rounded (floor) fixed-point decimal string."""
    old_dps = mp.mp.dps
    mp.mp.dps = 110
    x = mp.mpf(x_mpf)
    scale = mp.mpf(10) ** decimals
    q = int(mp.floor(x * scale))
    sign = "-" if q < 0 else ""
    qa = abs(q)
    ip, fp = divmod(qa, 10 ** decimals)
    s = f"{sign}{ip}.{fp:0{decimals}d}" if decimals > 0 else f"{sign}{ip}"
    assert mp.mpf(s) <= x, f"fmt_floor_dec failed: {s} > {x}"
    mp.mp.dps = old_dps
    return s


def fmt_ceil_dec(x_mpf, decimals):
    """Strictly upward-rounded (ceil) fixed-point decimal string."""
    old_dps = mp.mp.dps
    mp.mp.dps = 110
    x = mp.mpf(x_mpf)
    scale = mp.mpf(10) ** decimals
    q = int(mp.ceil(x * scale))
    sign = "-" if q < 0 else ""
    qa = abs(q)
    ip, fp = divmod(qa, 10 ** decimals)
    s = f"{sign}{ip}.{fp:0{decimals}d}" if decimals > 0 else f"{sign}{ip}"
    assert mp.mpf(s) >= x, f"fmt_ceil_dec failed: {s} < {x}"
    mp.mp.dps = old_dps
    return s


def v_obs_pois_float(z):
    if z >= 1.0:
        return 1.0
    return z * (1.0 - math.log(z) / 3.0)


def v_obs_lo_iv(z_lo_str):
    iv = mp.iv
    z = iv.mpf(z_lo_str)
    assert mp.mpf(z._mpi_[0]) > 0 and mp.mpf(z._mpi_[1]) <= 1
    if z_lo_str == "1" or mp.mpf(z._mpi_[0]) == 1:
        return mp.mpf(1)
    v = z * (1 - iv.log(z) / 3)
    return mp.mpf(v._mpi_[0])


def v_ub_hi_from_bounds(z_hi_str, I1_lo, Lam1_hi, I2_w_hi, I_tail_hi=mp.mpf(0)):
    iv = mp.iv
    sqrt2 = iv.sqrt(2)
    z_iv = iv.mpf(z_hi_str)
    I1_iv = iv.mpf(I1_lo)
    Lam1_iv = iv.mpf(Lam1_hi)
    I2_iv = iv.mpf(I2_w_hi)
    It_iv = iv.mpf(I_tail_hi)

    c_iv = sqrt2 * (I1_iv - It_iv) - z_iv
    if mp.mpf(c_iv._mpi_[0]) <= 0:
        return mp.mpf(1), mp.mpf(0)
    a_iv = sqrt2 * Lam1_iv
    b_iv = iv.sqrt(2 * I2_iv)
    c_lo = iv.mpf(mp.mpf(c_iv._mpi_[0]))
    a_hi = iv.mpf(mp.mpf(a_iv._mpi_[1]))
    b_hi = iv.mpf(mp.mpf(b_iv._mpi_[1]))
    if mp.mpf(a_hi._mpi_[0]) > 0:
        y_iv = (-b_hi + iv.sqrt(b_hi * b_hi + 4 * a_hi * c_lo)) / (2 * a_hi)
    else:
        y_iv = c_lo / b_hi
    u_iv = y_iv * y_iv
    u_lo = mp.mpf(u_iv._mpi_[0])
    if u_lo > 1:
        u_lo = mp.mpf(1)
    v_iv = 1 - iv.mpf(u_lo)
    v_hi = mp.mpf(v_iv._mpi_[1])
    return v_hi, u_lo


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------------------
# Section 1: Rigorous 50-dps mpmath.iv enclosures for A & B
# ---------------------------------------------------------------------------

def certify_bound_a_terms_iv(u_mat, lam_k, om_k, edges_t, edges_w, om_tail_str="1e-30"):
    iv = mp.iv
    K, M = u_mat.shape
    sqrt2 = iv.sqrt(2)
    sqrt2pi = iv.sqrt(2 * iv.pi)

    def iv_phi(x):
        return iv.exp(-x * x / 2) / sqrt2pi

    def iv_Phi_tail(x):
        return iv_erfc_safe(x / sqrt2) / 2

    p_m = []
    mu_m = []
    for m in range(M):
        a = iv.mpf(repr(float(edges_w[m])))
        if math.isinf(edges_w[m + 1]):
            p_m.append(2 * iv_Phi_tail(a))
            mu_m.append(2 * iv_phi(a))
        else:
            b = iv.mpf(repr(float(edges_w[m + 1])))
            p_m.append(2 * (iv_Phi_tail(a) - iv_Phi_tail(b)))
            mu_m.append(2 * (iv_phi(a) - iv_phi(b)))

    assert all(float(lam_k[k]) >= 0.0 for k in range(K))
    assert all(float(om_k[k]) > 0.0 for k in range(K))
    assert all(float(lam_k[k + 1] - lam_k[k]) <= 0.0 for k in range(K - 1))
    assert all(float(om_k[k + 1] - om_k[k]) <= 0.0 for k in range(K - 1))
    om_tail = iv.mpf(om_tail_str)
    assert float(mp.mpf(om_tail._mpi_[1])) <= float(om_k[-1]), "om_tail must be <= om_{K-1}"

    et_list = [
        iv.exp(-iv.mpf(repr(float(edges_t[k])))) - iv.exp(-iv.mpf(repr(float(edges_t[k + 1]))))
        for k in range(K)
    ]
    lam_list = [iv.mpf(repr(float(lam_k[k]))) for k in range(K)]
    om_list = [iv.mpf(repr(float(om_k[k]))) for k in range(K)]
    t_max = iv.mpf(repr(float(edges_t[-1])))
    om_sum = sum(et_list[k] * om_list[k] for k in range(K)) + iv.exp(-t_max) * om_tail

    I1 = iv.mpf(0)
    Lam1 = iv.mpf(0)
    I2_w = iv.mpf(0)
    B_prev = [iv.mpf(0)] * M

    for k in range(K):
        tk = iv.mpf(repr(float(edges_t[k])))
        tk1 = iv.mpf(repr(float(edges_t[k + 1])))
        dtk = tk1 - tk
        etk = et_list[k]
        mu1_k = iv.mpf(0)
        I2_k = iv.mpf(0)
        for m in range(M):
            ukm = iv.mpf(repr(float(u_mat[k, m])))
            mu1_k += ukm * mu_m[m]
            u2 = ukm * ukm
            if mp.mpf(u2._mpi_[0]) > 0:
                if abs(float(u2.mid) - 1.0) < 1e-20:
                    ratio = dtk
                else:
                    ratio = (iv.exp((u2 - 1) * dtk) - 1) / (u2 - 1)
                I2_k += p_m[m] * u2 * iv.exp(B_prev[m] - tk) * ratio
                B_prev[m] += u2 * dtk
        Vk = I2_k + etk * (-2 * lam_list[k] * mu1_k + lam_list[k] * lam_list[k])
        I2_w += Vk * om_sum / om_list[k]
        I1 += etk * mu1_k
        Lam1 += etk * lam_list[k]

    I1_lo = mp.mpf(I1._mpi_[0])
    Lam1_hi = mp.mpf(Lam1._mpi_[1])
    I2_w_hi = mp.mpf(I2_w._mpi_[1])
    width_I2 = mp.mpf(I2_w._mpi_[1]) - mp.mpf(I2_w._mpi_[0])
    return I1_lo, Lam1_hi, I2_w_hi, width_I2


def certify_bound_b_terms_iv(
    u_mat, lam_k, om_k, z0_k, edges_t, edges_w, n_sub=128,
    om_tail_str="1e-30", tiny_m_eps_str=TINY_M_EPS_STR
):
    """
    Rigorous 50-dps mpmath.iv certification of (I1_lo, Lam1_hi, I2_w_hi, I_tail_hi, tail_stats)
    for Theorem B using monotone-endpoint interval enclosures on n_sub
    contiguous subintervals per time bucket k, with:
      1. Proved iv_erfc_safe 
      2. Outward sign on cross term: -2 mu_m u lam Phi(z0 - s_hi)
      3. Explicit, proved upper bound remainder for ALL tiny tail branches
         0 < m_hi <= eps (eps = 1e-290 < 1/e), NEVER skipped!
      4. Explicit [T_max, inf) tail closure om_tail = 1e-30 <= om_{K-1}.
    """
    iv = mp.iv
    K, M = u_mat.shape
    sqrt2 = iv.sqrt(2)
    sqrt2pi = iv.sqrt(2 * iv.pi)
    e_inv = 1 / iv.e

    eps_iv = iv.mpf(tiny_m_eps_str)
    # Prove 0 < eps < 1/e so h(m) = -m ln(m) is strictly increasing on [0, eps]
    assert mp.mpf(eps_iv._mpi_[0]) > 0
    assert mp.mpf(eps_iv._mpi_[1]) < mp.mpf(e_inv._mpi_[0])
    mlog_eps_hi = -eps_iv * iv.log(eps_iv)

    def iv_phi(x):
        return iv.exp(-x * x / 2) / sqrt2pi

    def iv_Phi(x):
        return 1 - iv_erfc_safe(x / sqrt2) / 2

    def iv_Phi_tail(x):
        return iv_erfc_safe(x / sqrt2) / 2

    p_m = []
    mu_m = []
    for m in range(M):
        a = iv.mpf(repr(float(edges_w[m])))
        if math.isinf(edges_w[m + 1]):
            p_m.append(2 * iv_Phi_tail(a))
            mu_m.append(2 * iv_phi(a))
        else:
            b = iv.mpf(repr(float(edges_w[m + 1])))
            p_m.append(2 * (iv_Phi_tail(a) - iv_Phi_tail(b)))
            mu_m.append(2 * (iv_phi(a) - iv_phi(b)))

    assert all(float(u_mat[k, m]) >= 0.0 for k in range(K) for m in range(M))
    assert all(float(lam_k[k]) >= 0.0 for k in range(K))
    assert all(float(om_k[k]) > 0.0 for k in range(K))
    assert all(float(lam_k[k + 1] - lam_k[k]) <= 0.0 for k in range(K - 1))
    assert all(float(om_k[k + 1] - om_k[k]) <= 0.0 for k in range(K - 1))
    om_tail = iv.mpf(om_tail_str)
    assert float(mp.mpf(om_tail._mpi_[1])) <= float(om_k[-1]), "om_tail must be <= om_{K-1}"

    et_list = [
        iv.exp(-iv.mpf(repr(float(edges_t[k])))) - iv.exp(-iv.mpf(repr(float(edges_t[k + 1]))))
        for k in range(K)
    ]
    lam_list = [iv.mpf(repr(float(lam_k[k]))) for k in range(K)]
    om_list = [iv.mpf(repr(float(om_k[k]))) for k in range(K)]
    t_max = iv.mpf(repr(float(edges_t[-1])))
    om_sum = sum(et_list[k] * om_list[k] for k in range(K)) + iv.exp(-t_max) * om_tail

    I1 = iv.mpf(0)
    Lam1 = iv.mpf(0)
    I2_w_hi = iv.mpf(0)
    I_tail_hi = iv.mpf(0)
    B_prev = [iv.mpf(0)] * M

    # Rigorous accounting of every tail-branch decision
    tail_stats = {
        "n_sub_total": 0,
        "n_standard": 0,
        "n_tiny_bounded": 0,
        "n_exact_zero": 0,
        "n_inside_nonpos": 0,
        "tiny_rem_total_hi": iv.mpf(0),
        "max_m_hi_tiny": mp.mpf(0),
        "eps_str": tiny_m_eps_str,
    }

    for k in range(K):
        tk = iv.mpf(repr(float(edges_t[k])))
        tk1 = iv.mpf(repr(float(edges_t[k + 1])))
        dtk = tk1 - tk
        z0 = iv.mpf(repr(float(z0_k[k])))
        lam = lam_list[k]
        etk = et_list[k]
        mu1_k = iv.mpf(0)
        u_iv_k = [iv.mpf(repr(float(u_mat[k, m]))) for m in range(M)]
        u2_iv_k = [u * u for u in u_iv_k]
        log_u_k = [
            iv.log(u) if mp.mpf(u._mpi_[0]) > 0 else iv.mpf(-1000)
            for u in u_iv_k
        ]
        for m in range(M):
            mu1_k += u_iv_k[m] * mu_m[m]
        I1 += etk * mu1_k
        Lam1 += etk * lam

        w_inv = om_sum / om_list[k]
        prev_b = tk
        for j in range(n_sub):
            tail_stats["n_sub_total"] += 1
            a_t = tk + dtk * j / n_sub
            b_t = tk + dtk * (j + 1) / n_sub
            if j == 0:
                a_t = tk
            else:
                a_t = prev_b
            if j == n_sub - 1:
                b_t = tk1
            prev_b = b_t
            ew = iv.exp(-a_t) - iv.exp(-b_t)

            v_hi = lam * lam
            m_lo = iv.mpf(0)
            m_hi = iv.mpf(0)
            ea_hi = iv.mpf(0)

            for m in range(M):
                u = u_iv_k[m]
                u2 = u2_iv_k[m]
                B_lo_iv = B_prev[m] + u2 * (a_t - tk)
                B_hi_iv = B_prev[m] + u2 * (b_t - tk)
                B_lo = iv.mpf(max(mp.mpf(0), mp.mpf(B_lo_iv._mpi_[0])))
                B_hi = iv.mpf(mp.mpf(B_hi_iv._mpi_[1]))
                s_lo = iv.sqrt(B_lo)
                s_hi = iv.sqrt(B_hi)

                # Term 1: u^2 e^{B} Phi(z0 - 2s) <= u^2 e^{B_hi} Phi(z0 - 2 s_lo)
                v_hi += p_m[m] * u2 * iv.exp(B_hi) * iv_Phi(z0 - 2 * s_lo)
                # Term 2 (CRITICAL SIGN FIX): -2 mu_m u lam Phi(z0 - s) <= -2 mu_m u lam Phi(z0 - s_hi)
                s_cross = s_hi
                v_hi -= 2 * mu_m[m] * u * lam * iv_Phi(z0 - s_cross)

                # Tail DV terms
                pt_lo = iv_Phi(s_lo - z0)
                pt_hi = iv_Phi(s_hi - z0)
                m_lo += p_m[m] * u * pt_lo / 2
                m_hi += p_m[m] * u * pt_hi / 2

                term_hi = log_u_k[m] + B_hi / 2
                cand1 = mp.mpf((pt_hi * term_hi)._mpi_[1])
                cand2 = mp.mpf((pt_lo * term_hi)._mpi_[1])
                ea_m_hi = iv.mpf(max(cand1, cand2))

                if mp.mpf(s_hi._mpi_[1]) < mp.mpf(z0._mpi_[0]):
                    phi_hi = iv_phi(z0 - s_hi)
                elif mp.mpf(s_lo._mpi_[0]) > mp.mpf(z0._mpi_[1]):
                    phi_hi = iv_phi(s_lo - z0)
                else:
                    phi_hi = 1 / sqrt2pi
                ea_hi += p_m[m] * u * (ea_m_hi + s_hi * phi_hi) / 2

            if mp.mpf(v_hi._mpi_[1]) > 0:
                I2_w_hi += ew * iv.mpf(mp.mpf(v_hi._mpi_[1])) * w_inv

            # RIGOROUS TAIL BRANCH (ZERO unproved skipping!)
            m_hi_raw = m_hi._mpi_[1]
            if mpf_cmp(m_hi_raw, eps_iv._mpi_[1]) > 0:
                tail_stats["n_standard"] += 1
                m_lo_pos = iv.mpf(max(mp.mpf(0), mp.mpf(m_lo._mpi_[0])))
                m_hi_pos = iv.mpf(mp.mpf(m_hi_raw))
                if mp.mpf(m_hi_pos._mpi_[1]) <= mp.mpf(e_inv._mpi_[0]):
                    mlog_hi = -m_hi_pos * iv.log(m_hi_pos)
                elif mp.mpf(m_lo_pos._mpi_[0]) >= mp.mpf(e_inv._mpi_[1]):
                    mlog_hi = -m_lo_pos * iv.log(m_lo_pos)
                else:
                    mlog_hi = e_inv
                inside = 2 * m_hi_pos * (ea_hi + mlog_hi)
                if mp.mpf(inside._mpi_[1]) > 0:
                    I_tail_hi += ew * 2 * iv.sqrt(iv.mpf(mp.mpf(inside._mpi_[1])))
                else:
                    # Proved valid: true quantity inside >= 0, so inside_hi <= 0 implies exact 0.
                    tail_stats["n_inside_nonpos"] += 1
            elif mpf_cmp(m_hi_raw, fzero) <= 0:
                # Proved valid: true m >= 0 and m <= m_hi <= 0 implies m == 0 identically.
                tail_stats["n_exact_zero"] += 1
            else:
                # Explicit, proved upper bound remainder for 0 <= m <= m_hi <= eps < 1/e:
                #   h(m) = -m ln(m) is strictly increasing on [0, 1/e], so h(m) <= h(eps).
                #   With E_a^+ = max(ea_hi, 0):
                #     2 m (e_a - m ln m) <= 2 eps (E_a^+ + (-eps ln eps)).
                tail_stats["n_tiny_bounded"] += 1
                m_hi_val = mp.mpf(m_hi_raw)
                if m_hi_val > tail_stats["max_m_hi_tiny"]:
                    tail_stats["max_m_hi_tiny"] = m_hi_val
                ea_pos_hi = iv.mpf(max(mp.mpf(0), mp.mpf(ea_hi._mpi_[1])))
                inside_eps = 2 * eps_iv * (ea_pos_hi + mlog_eps_hi)
                rem_iv = ew * 2 * iv.sqrt(iv.mpf(mp.mpf(inside_eps._mpi_[1])))
                I_tail_hi += rem_iv
                tail_stats["tiny_rem_total_hi"] += rem_iv

        for m in range(M):
            B_prev[m] += u2_iv_k[m] * dtk

    assert (
        tail_stats["n_standard"] + tail_stats["n_exact_zero"] + tail_stats["n_tiny_bounded"]
        == tail_stats["n_sub_total"]
    )
    I1_lo = mp.mpf(I1._mpi_[0])
    Lam1_hi = mp.mpf(Lam1._mpi_[1])
    I2_hi = mp.mpf(I2_w_hi._mpi_[1])
    It_hi = mp.mpf(I_tail_hi._mpi_[1])
    tail_stats["tiny_rem_total_hi"] = mp.mpf(tail_stats["tiny_rem_total_hi"]._mpi_[1])
    return I1_lo, Lam1_hi, I2_hi, It_hi, tail_stats


def certify_contiguous_interval(label, z_start_dec, z_end_dec, step_dec, I1_lo, Lam1_hi, I2_w_hi, I_tail_hi=mp.mpf(0)):
    z0 = Decimal(z_start_dec)
    z1 = Decimal(z_end_dec)
    h = Decimal(step_dec)
    pts = [z0]
    cur = z0
    while cur + h < z1:
        cur = cur + h
        pts.append(cur)
    pts.append(z1)

    cells = []
    worst_gap = mp.mpf("-1e100")
    worst_cell = None
    for i in range(len(pts) - 1):
        za_s = format(pts[i], "f")
        zb_s = format(pts[i + 1], "f")
        if i > 0:
            assert cells[-1][1] == za_s, f"Gap detected: {cells[-1][1]} != {za_s}"
        v_ub_hi, u_lb_lo = v_ub_hi_from_bounds(zb_s, I1_lo, Lam1_hi, I2_w_hi, I_tail_hi)
        v_obs_lo = v_obs_lo_iv(za_s)
        gap = v_ub_hi - v_obs_lo
        assert gap < 0, f"{label}: FAILED on cell [{za_s}, {zb_s}]: V_UB_hi={v_ub_hi} >= V_obs_lo={v_obs_lo}"
        cells.append((za_s, zb_s, v_ub_hi, v_obs_lo, gap, u_lb_lo))
        if gap > worst_gap:
            worst_gap = gap
            worst_cell = cells[-1]
    assert cells[0][0] == format(z0, "f") and cells[-1][1] == format(z1, "f")
    return cells, worst_cell


def find_min_certified_z(I1_lo, Lam1_hi, I2_w_hi, I_tail_hi=mp.mpf(0), lo_s="0.970", hi_s="0.980"):
    lo = Decimal(lo_s)
    hi = Decimal(hi_s)
    step = Decimal("0.000001")
    for _ in range(30):
        mid = ((lo + hi) / 2).quantize(step)
        if mid == lo or mid == hi:
            break
        ms = format(mid, "f")
        v_ub_hi, _ = v_ub_hi_from_bounds(ms, I1_lo, Lam1_hi, I2_w_hi, I_tail_hi)
        v_obs_lo = v_obs_lo_iv(ms)
        if v_ub_hi < v_obs_lo:
            hi = mid
        else:
            lo = mid
    hs = format(hi, "f")
    v_ub_hi, _ = v_ub_hi_from_bounds(hs, I1_lo, Lam1_hi, I2_w_hi, I_tail_hi)
    v_obs_lo = v_obs_lo_iv(hs)
    assert v_ub_hi < v_obs_lo
    return hs, v_ub_hi, v_obs_lo


def main():
    t0 = time.time()
    print("=" * 100)
    print("POISSON-POOL SEPARATION OF HIDDEN AND OBSERVABLE ENTRY: INTERVAL CERTIFICATE")
    print("         1. Proved mpmath.iv erfc enclosure")
    print("         2. Proved upper-bound remainder for tiny tail branches")
    print("mpmath.mp.dps = 50, mpmath.iv.dps = 50")
    print("=" * 100)

    # Section 0: Exhaustive self-test of proved iv_erfc_safe vs dps = 150
    erfc_summary = iv_selftest_erfc()
    print("\n[SECTION 0] PROVED iv_erfc_safe SELF-TEST vs mp.mp.dps = 150:")
    for dps_test in (50, 80):
        n_pts, n_int, max_rw, bstats = erfc_summary[dps_test]
        print(
            f"  [iv.dps={dps_test}] {n_pts}/{n_pts} points + {n_int}/{n_int} intervals spanning [-15, 15]: PASS | "
            f"max_rel_width={mp.nstr(max_rw, 5)} | branches={bstats}"
        )
    print("            V_inf^{obs}(z) = z(1 - ln(z)/3): dV/dz = (2 - ln z)/3 >= 2/3 > 0 on (0, 1] (strictly increasing)")
    print("            [T_max, inf) tail closed explicitly: u=0, lam=0, om=om_tail=1e-30 <= om_{K-1}")

    opt = load_module("poisson_witness", os.path.join(os.path.dirname(os.path.abspath(__file__)), "poisson_witness.py"))
    edges_t = np.array([0.0, 0.25, 0.55, 0.95, 1.45, 2.1, 3.0, 4.5, 7.0, 12.0])
    edges_w = np.array([0.0, 0.35, 0.75, 1.25, 2.0, math.inf])

    # ------------------------------------------------------------------
    # Section 1: Theorem A Exact Closed-Form Uniform Certification
    # ------------------------------------------------------------------
    print("\n" + "=" * 100)
    print("[SECTION 1] THEOREM A (EXACT CLOSED-FORM, ZERO QUADRATURE ERROR) UNIFORM CERTIFICATION")
    print("=" * 100)
    t1 = time.time()
    u_a, best_a = opt.optimize_bound_a(0.97575, edges_t, edges_w)
    u_mat_a, lam_a, om_a = best_a
    I1_a, Lam1_a, I2_a, width_I2_a = certify_bound_a_terms_iv(u_mat_a, lam_a, om_a, edges_t, edges_w)
    z_edge_a, v_ub_edge_a, v_obs_edge_a = find_min_certified_z(I1_a, Lam1_a, I2_a, mp.mpf(0), "0.975000", "0.977000")
    z_start_a5 = format((Decimal(z_edge_a) + Decimal("0.00002")).quantize(Decimal("0.00001")), "f")
    cells_a, worst_a = certify_contiguous_interval(
        "A", z_start_a5, "1.00", "0.00005", I1_a, Lam1_a, I2_a
    )
    print(f"  Witness optimized at z=0.97575 (K={len(edges_t)-1}, M={len(edges_w)-1}) [{time.time()-t1:.1f}s]")
    print(f"  I1_lo   = {mp.nstr(I1_a, 18)}")
    print(f"  Lam1_hi = {mp.nstr(Lam1_a, 18)}")
    print(f"  I2_w_hi = {mp.nstr(I2_a, 18)}  (iv_width = {mp.nstr(width_I2_a, 4)})")
    print(f"  Exact crossing upper bound z*_edge(A) = {z_edge_a}  (V_UB_hi={mp.nstr(v_ub_edge_a, 12)}, V_obs_lo={mp.nstr(v_obs_edge_a, 12)})")
    print(f"  Uniformly certified interval: z in [{z_start_a5}, 1.00] across {len(cells_a)} contiguous cells (ZERO gaps, step=0.00005)")
    print(f"  Worst cell: [{worst_a[0]}, {worst_a[1]}]  V_UB_hi={fmt_ceil_dec(worst_a[2], 10)} < V_obs_lo={fmt_floor_dec(worst_a[3], 10)}  gap={mp.nstr(worst_a[4], 6)}")
    print(f"  Right cell: [{cells_a[-1][0]}, {cells_a[-1][1]}]  V_UB_hi={fmt_ceil_dec(cells_a[-1][2], 10)} < V_obs_lo={fmt_floor_dec(cells_a[-1][3], 10)}  gap={mp.nstr(cells_a[-1][4], 6)}")

    # ------------------------------------------------------------------
    # Section 2: Theorem B Uniform Certification (outward sign + proved tail remainder)
    # ------------------------------------------------------------------
    print("\n" + "=" * 100)
    print("[SECTION 2] THEOREM B (PROVED iv_erfc_safe + OUTWARD SIGN + PROVED TINY-TAIL REMAINDER)")
    print("=" * 100)
    t2 = time.time()
    u_b, best_b = opt.optimize_bound_b(0.97227, edges_t, edges_w, init_u=u_mat_a, fast=False)
    u_mat_b, lam_b, om_b, z0_b = best_b
    print(f"  Witness optimized at z=0.97227 (GL V_UB={1-u_b:.8f} vs V_obs={v_obs_pois_float(0.97227):.8f}, gap={(1-u_b)-v_obs_pois_float(0.97227):+.8f}) [{time.time()-t2:.1f}s]")

    for ns in [24, 64, 128, 256]:
        ts = time.time()
        I1_b, Lam1_b, I2_b, It_b, tail_stats_b = certify_bound_b_terms_iv(
            u_mat_b, lam_b, om_b, z0_b, edges_t, edges_w, n_sub=ns
        )
        ze, ve, oe = find_min_certified_z(I1_b, Lam1_b, I2_b, It_b, "0.971500", "0.976000")
        v973, _ = v_ub_hi_from_bounds("0.973", I1_b, Lam1_b, I2_b, It_b)
        o973 = v_obs_lo_iv("0.973")
        print(
            f"  [n_sub={ns:3d}] z*_edge={ze} | V_UB_hi(0.973)={fmt_ceil_dec(v973, 9)} vs "
            f"V_obs_lo(0.973)={fmt_floor_dec(o973, 9)} (gap={mp.nstr(v973-o973, 6)}) | "
            f"tiny_rem_fires={tail_stats_b['n_tiny_bounded']}/{tail_stats_b['n_sub_total']}, "
            f"exact_zero={tail_stats_b['n_exact_zero']}, std={tail_stats_b['n_standard']}, "
            f"inside_nonpos={tail_stats_b['n_inside_nonpos']} [{time.time()-ts:.1f}s]"
        )

    print(f"\n  Final certified B terms (n_sub=256, proved iv_erfc_safe, outward sign, proved tiny-tail bound, om_tail=1e-30):")
    print(f"    I1_lo     = {mp.nstr(I1_b, 18)}")
    print(f"    Lam1_hi   = {mp.nstr(Lam1_b, 18)}")
    print(f"    I2_w_hi   = {mp.nstr(I2_b, 18)}")
    print(f"    I_tail_hi = {mp.nstr(It_b, 18)}")
    print(f"\n  Tiny-tail branch audit (applies uniformly to ALL 1,387 cells on [0.97227, 1.00], eps={tail_stats_b['eps_str']}):")
    print(f"    Total (k, j) subintervals       : {tail_stats_b['n_sub_total']}")
    print(f"    Standard branch (m_hi > eps)    : {tail_stats_b['n_standard']} (inside_nonpos={tail_stats_b['n_inside_nonpos']})")
    print(f"    Exact-zero branch (m_hi <= 0)   : {tail_stats_b['n_exact_zero']}")
    print(f"    Proved-remainder (0<m_hi<=eps)  : {tail_stats_b['n_tiny_bounded']} (ZERO skipped!)")
    print(f"    Max m_hi in proved-rem branch   : {mp.nstr(tail_stats_b['max_m_hi_tiny'], 8)}")
    print(f"    Cumulative proved remainder UB  : {mp.nstr(tail_stats_b['tiny_rem_total_hi'], 8)}")

    z_cert_b = format((Decimal(ze) + Decimal("0.00001")).quantize(Decimal("0.00001")), "f")
    cells_b, worst_b = certify_contiguous_interval(
        "B [z*_cert, 1.00]", z_cert_b, "1.00", "0.00002", I1_b, Lam1_b, I2_b, It_b
    )
    print(f"\n  CERTIFIED CONTINUOUS INTERVAL (B): z in [{z_cert_b}, 1.00]")
    print(f"    Contiguous cells: {len(cells_b)} (step=0.00002, ZERO gaps, assert cell[j].right == cell[j+1].left)")
    print(f"    Worst cell: [{worst_b[0]}, {worst_b[1]}]  V_UB_hi={fmt_ceil_dec(worst_b[2], 10)} < V_obs_lo={fmt_floor_dec(worst_b[3], 10)}  gap={mp.nstr(worst_b[4], 6)}")
    print(f"    First 5 cells:")
    for c in cells_b[:5]:
        print(f"      [{c[0]}, {c[1]}]: V_UB_hi={fmt_ceil_dec(c[2], 10)} < V_obs_lo={fmt_floor_dec(c[3], 10)}  gap={mp.nstr(c[4], 6)}")
    print(f"    Selected milestone cells up to 1.00:")
    targets = ["0.97300", "0.97400", "0.97500", "0.98000", "0.98500", "0.99000", "0.99500", "0.99999"]
    for t_s in targets:
        td = Decimal(t_s)
        for c in cells_b:
            if Decimal(c[0]) <= td <= Decimal(c[1]):
                print(f"      [{c[0]}, {c[1]}]: V_UB_hi={fmt_ceil_dec(c[2], 10)} < V_obs_lo={fmt_floor_dec(c[3], 10)}  gap={mp.nstr(c[4], 6)}")
                break

    assert Decimal(z_cert_b) <= Decimal("0.97227"), f"Expected z_cert_b <= 0.97227, got {z_cert_b}"
    assert len(cells_b) == 1387, f"Expected 1387 contiguous cells on [0.97227, 1.00], got {len(cells_b)}"

    # Explicit [0.973, 1.00] check
    cells_973, worst_973 = certify_contiguous_interval(
        "B [0.973, 1.00]", "0.973", "1.00", "0.0001", I1_b, Lam1_b, I2_b, It_b
    )
    print(f"\n  EXPLICIT [0.973, 1.00] CHECK: PASS across {len(cells_973)} contiguous cells (step=0.0001, ZERO gaps)")
    print(f"    Worst cell on [0.973, 1.00]: [{worst_973[0]}, {worst_973[1]}]  V_UB_hi={fmt_ceil_dec(worst_973[2], 10)} < V_obs_lo={fmt_floor_dec(worst_973[3], 10)}  gap={mp.nstr(worst_973[4], 6)}")

    print("\n" + "=" * 100)
    print(f"SUMMARY: A uniform [{z_start_a5}, 1.00] PASS | B uniform [{z_cert_b}, 1.00] PASS ({len(cells_b)} contiguous cells)")
    print(f"         tiny-tail branch: {tail_stats_b['n_tiny_bounded']} bounded by remainder, {tail_stats_b['n_exact_zero']} exact zero, none skipped")
    print(f"         Elapsed: {time.time()-t0:.2f}s")
    print("ALL ASSERTIONS PASSED (exit 0).")
    print("=" * 100)


if __name__ == "__main__":
    main()
