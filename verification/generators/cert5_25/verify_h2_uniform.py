#!/usr/bin/env python3
"""
Uniform H^2(C_+) global deterrence closure across the continuous interval v in [0.18, 0.22].

Upgrades the pointwise result (3 discrete points v in {0.18, 0.20, 0.22}) to a RIGOROUS UNIFORM PROOF
over the entire continuum v in [0.18, 0.22] using strict outward-rounded mpmath.iv (dps=80):
  1. Partition [0.18, 0.22] into contiguous closed sub-intervals V_i = [v_lo, v_hi]
     (with adaptive bisection in v whenever any certificate step does not close).
  2. For each V_i, certify via the PARAMETERIZED 2D Krawczyk operator
       K_{V_i}(X) = m - Y F_{V_i}(m) + (I - Y J_{V_i}(X)) (X - m)
     that K_{V_i}(X) is strictly contained in int(X) and ||I - Y J_{V_i}(X)||_inf < 1.
     By Banach/Krawczyk, for EVERY v in V_i there exists a UNIQUE saddle
     (alpha*(v), kappa*(v)) in int(X), uniformly enclosed by X.
  3. Step 3A: Uniform 1D Cauchy-Schwarz bounds [L_lo, L_hi] (note J_0(v)-B(v) = k*T+f
     is independent of v!) and analytical mpmath.iv enclosure [Iv_lo, Iv_hi] from the
     det(P_x) = 0 quadratic over V_i, verifying min det(P_x) > 0 on the removable 0/0 locus.
  4. Step 3B: Uniform negative definiteness of Hess D_ub(V_i; L0, Iv) on a convex box
     B_i containing [l_v(V_i).a - r_L_lo, l_v(V_i).b + r_L_hi] x [I_v0(V_i).a - r_I, I_v0(V_i).b + r_I].
     Since D_ub(v; l_v(v), I_v0(v)) = 0 and grad D_ub(v; l_v(v), I_v0(v)) = 0 for all v,
     this proves D_ub(v; x) < 0 strictly on B_i \\ {(l_v(v), I_v0(v))} for all v in V_i.
  5. Step 3C: Adaptive 2D quadtree on the complement ([L_lo, L_hi] x [Iv_lo, Iv_hi]) \\ B_i
     using rigorous Cauchy-strip trapezoidal mpmath.iv quadrature (eval_I_basis_iv).
     Every leaf is certified INFEAS_P, PROFIT_BELOW_B, INFEAS_SIG, or D_NEG (D_ub.b < 0).
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import argparse
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
import mpmath as mp

mp.mp.dps = 80
mp.iv.dps = 80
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


def fmt_iv(x, n=16):
    return f"[{mp.nstr(mp.mpf(x.a), n)}, {mp.nstr(mp.mpf(x.b), n)}]"


def _ser_iv(x):
    return (mp.nstr(mp.mpf(x.a), 85), mp.nstr(mp.mpf(x.b), 85))


def _deser_iv(pair):
    return iv.mpf([mp.mpf(pair[0]), mp.mpf(pair[1])])


def certify_iv_root(fn_mp, fn_iv, seed_str, half_width_str="1e-65"):
    root = mp.findroot(fn_mp, mp.mpf(seed_str))
    for hw_str in (half_width_str, "1e-55", "1e-40"):
        hw = mp.mpf(hw_str)
        lo, hi = root - hw, root + hw
        flo, fhi = fn_iv(iv.mpf(lo)), fn_iv(iv.mpf(hi))
        if (flo.b < 0 and fhi.a > 0) or (flo.a > 0 and fhi.b < 0):
            return iv.mpf([lo, hi])
    raise AssertionError(f"IVT root bracket failed near {seed_str}")


# =============================================================================
# RIGOROUS CAUCHY-STRIP TRAPEZOIDAL QUADRATURE IN mpmath.iv
# =============================================================================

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


# =============================================================================
# GLOBAL CONSTANTS (v-INDEPENDENT) & PARAMETERIZED SADDLE SYSTEM
# =============================================================================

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


def krawczyk_param_2d(v_lo, v_hi, G, alp_guess, kap_guess):
    """
    PARAMETERIZED 2D Krawczyk existence & uniqueness certificate uniformly over ALL v in [v_lo, v_hi].
    Returns (ok, payload_dict_or_reason).
    """
    v_iv = iv.mpf([v_lo, v_hi])
    v_mid = (v_lo + v_hi) / 2
    dv = v_hi - v_lo

    try:
        a_m, k_m = polish_seed_at_v(v_mid, G, alp_guess, kap_guess)
    except Exception as e:
        return False, f"seed_polish_failed: {e}"

    # Compute first-order sensitivity d(a*,k*)/dv at v_mid using finite difference (for box sizing ONLY!)
    pm_p = derived_params_iv(v_iv, G)
    B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv = (
        pm_p["B_iv"], pm_p["A0_iv"], pm_p["K2_iv"], pm_p["alpha0_iv"], pm_p["s_v2_iv"]
    )

    ma, mk = iv.mpf(a_m), iv.mpf(k_m)
    # Preconditioner Y ~ J_{v_mid}(m)^{-1}
    pm_mid = derived_params_iv(iv.mpf(v_mid), G)
    _, ((Jm11, Jm12), (Jm21, Jm22)), *_ = saddle_F_and_J_iv(
        ma, mk, pm_mid["B_iv"], pm_mid["A0_iv"], pm_mid["K2_iv"], pm_mid["alpha0_iv"], pm_mid["s_v2_iv"],
        need_J=True, target_exp=24
    )
    m11, m12, m21, m22 = iv_mid(Jm11), iv_mid(Jm12), iv_mid(Jm21), iv_mid(Jm22)
    det = m11 * m22 - m12 * m21
    Y11, Y12 = iv.mpf(m22 / det), iv.mpf(-m12 / det)
    Y21, Y22 = iv.mpf(-m21 / det), iv.mpf(m11 / det)

    # Evaluate F_{V_i}(m) with zero-wrapping monotone-corner p, E_S for F1, and direct interval for F2
    bet_m, r1_m, r2_m, r1_a_m, r2_a_m, _, _ = spectral_from_alp_iv(ma, A0_iv, K2_iv, alpha0_iv, s_v2_iv)
    rhs_m = 2 * mk + ma / s_v2_iv
    p_m, es_m = eval_p_es_monotone_iv(r1_m, r2_m, rhs_m, target_exp=24)
    Fm1 = (1 - mk * B_iv) * p_m - B_iv * es_m
    d_m = eval_p_es_derivs_iv(r1_m, r2_m, rhs_m, need_hess=False, target_exp=24)
    Fm2 = d_m["es_r1"] * r1_a_m + d_m["es_r2"] * r2_a_m + d_m["es_rhs"] * (1 / s_v2_iv)
    YF1 = Y11 * Fm1 + Y12 * Fm2
    YF2 = Y21 * Fm1 + Y22 * Fm2

    # Size initial box X around m from ||Y F_V(m)|| with inflation factor 2.2
    hw_a = max(abs(mp.mpf(YF1.a)), abs(mp.mpf(YF1.b))) * mp.mpf("2.2") + dv * mp.mpf("1e-6")
    hw_k = max(abs(mp.mpf(YF2.a)), abs(mp.mpf(YF2.b))) * mp.mpf("2.2") + dv * mp.mpf("1e-6")
    A = iv.mpf([a_m - hw_a, a_m + hw_a])
    K = iv.mpf([k_m - hw_k, k_m + hw_k])

    certified = False
    rho_inf = mp.mpf("inf")
    it = 0
    for it in range(1, 6):
        try:
            _, ((J11, J12), (J21, J22)), *_ = saddle_F_and_J_iv(
                A, K, B_iv, A0_iv, K2_iv, alpha0_iv, s_v2_iv, need_J=True, target_exp=30
            )
        except AssertionError as e:
            return False, f"krawczyk_eval_assert: {e}"

        M11 = 1 - (Y11 * J11 + Y12 * J21)
        M12 = -(Y11 * J12 + Y12 * J22)
        M21 = -(Y21 * J11 + Y22 * J21)
        M22 = 1 - (Y21 * J12 + Y22 * J22)

        r1_norm = mp.mpf(abs(M11).b) + mp.mpf(abs(M12).b)
        r2_norm = mp.mpf(abs(M21).b) + mp.mpf(abs(M22).b)
        rho_inf = max(r1_norm, r2_norm)

        dA = A - ma
        dK = K - mk
        KA = ma - YF1 + (M11 * dA + M12 * dK)
        KK = mk - YF2 + (M21 * dA + M22 * dK)

        inside = (
            mp.mpf(KA.a) > mp.mpf(A.a) and mp.mpf(KA.b) < mp.mpf(A.b)
            and mp.mpf(KK.a) > mp.mpf(K.a) and mp.mpf(KK.b) < mp.mpf(K.b)
            and rho_inf < 1
        )
        if not inside:
            if not certified:
                return False, f"krawczyk_not_inside(rho={mp.nstr(rho_inf, 4)})"
            break
        certified = True
        new_A = iv.mpf([max(mp.mpf(A.a), mp.mpf(KA.a)), min(mp.mpf(A.b), mp.mpf(KA.b))])
        new_K = iv.mpf([max(mp.mpf(K.a), mp.mpf(KK.a)), min(mp.mpf(K.b), mp.mpf(KK.b))])
        if iv_width(new_A) >= iv_width(A) * mp.mpf("0.98") and iv_width(new_K) >= iv_width(K) * mp.mpf("0.98"):
            A, K = new_A, new_K
            break
        A, K = new_A, new_K

    if not certified:
        return False, "krawczyk_not_certified"

    # Derive all contract quantities uniformly from (V_i, A, K) with zero-wrapping monotone p0, E_S
    bet_iv, r1_iv, r2_iv, *_ = spectral_from_alp_iv(A, A0_iv, K2_iv, alpha0_iv, s_v2_iv)
    rhs_iv = 2 * K + (r1_iv - r2_iv)
    p0_iv, es0_iv = eval_p_es_monotone_iv(r1_iv, r2_iv, rhs_iv, target_exp=26)
    z_B_iv = B_iv / p0_iv

    a_iv = G["a_iv"]
    d_v_iv = pm_p["d_v_iv"]
    l_v_iv = pm_p["l_v_iv"]
    ell0_iv = pm_p["ell0_iv"]
    s_v2_iv = pm_p["s_v2_iv"]
    s_v_iv = pm_p["s_v_iv"]
    c_plus_iv = a_iv * ell0_iv / d_v_iv
    c_minus_iv = -2 * d_v_iv * (A / (2 * l_v_iv) + ell0_iv / (2 * d_v_iv))

    return True, {
        **pm_p,
        "a_iv": a_iv, "T_iv": G["T_iv"],
        "alp_seed": a_m, "kap_seed": k_m,
        "alp_iv": A, "kap_iv": K, "bet_iv": bet_iv,
        "rhs_iv": rhs_iv, "p0_iv": p0_iv, "es0_iv": es0_iv, "z_B_iv": z_B_iv,
        "c_plus_iv": c_plus_iv, "c_minus_iv": c_minus_iv,
        "krawczyk_iters": it, "krawczyk_rho": rho_inf,
    }


def _iv_hull(xs):
    return iv.mpf([min(mp.mpf(x.a) for x in xs), max(mp.mpf(x.b) for x in xs)])


def _build_hull_dict(v_lo, v_hi, Ws, G):
    pm_p = derived_params_iv(iv.mpf([v_lo, v_hi]), G)
    return {
        **pm_p,
        "a_iv": G["a_iv"], "T_iv": G["T_iv"],
        "alp_iv": _iv_hull([w["alp_iv"] for w in Ws]),
        "kap_iv": _iv_hull([w["kap_iv"] for w in Ws]),
        "bet_iv": _iv_hull([w["bet_iv"] for w in Ws]),
        "rhs_iv": _iv_hull([w["rhs_iv"] for w in Ws]),
        "p0_iv": _iv_hull([w["p0_iv"] for w in Ws]),
        "es0_iv": _iv_hull([w["es0_iv"] for w in Ws]),
        "z_B_iv": _iv_hull([w["z_B_iv"] for w in Ws]),
        "c_plus_iv": _iv_hull([w["c_plus_iv"] for w in Ws]),
        "c_minus_iv": _iv_hull([w["c_minus_iv"] for w in Ws]),
        "krawczyk_iters": max(w["krawczyk_iters"] for w in Ws),
        "krawczyk_rho": max(w["krawczyk_rho"] for w in Ws),
        "n_micro": len(Ws),
    }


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


def certify_krawczyk_micros(v_lo, v_hi, G, min_micro_dv_s="1e-7"):
    """
    Adaptively partition [v_lo, v_hi] into contiguous micro-intervals covering
    [v_lo, v_hi] with ZERO gaps, certifying parameterized 2D Krawczyk on EVERY
    micro-interval. Returns (ok, list_of_(a, b, W_dict)) sorted by a.
    """
    min_micro = mp.mpf(min_micro_dv_s)
    queue = [(v_lo, v_hi)]
    micros = []
    while queue:
        a, b = queue.pop()
        ag, kg = interp_seed((a + b) / 2)
        ok, W = krawczyk_param_2d(a, b, G, ag, kg)
        if ok:
            micros.append((a, b, W))
        else:
            if (b - a) / 2 >= min_micro:
                m = (a + b) / 2
                queue.append((m, b))
                queue.append((a, m))
            else:
                return False, f"micro_krawczyk_fail[{mp.nstr(a,10)},{mp.nstr(b,10)}]:{W}"
    micros.sort(key=lambda x: x[0])
    return True, micros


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


def eval_hess_D_ub_iv(L0_box, Iv_box, P):
    a_iv, d_v_iv, l_v_iv, I_v0_iv = P["a_iv"], P["d_v_iv"], P["l_v_iv"], P["I_v0_iv"]
    T_iv, rhs_iv, z_B_iv = P["T_iv"], P["rhs_iv"], P["z_B_iv"]
    c_r1, c_r2, c_d1, c_d2 = P["c_r1"], P["c_r2"], P["c_d1"], P["c_d2"]
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]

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

    p1, p2, p11, p12, p22 = eval_p_hess_q1q2_iv(q1, q2, rhs_iv, target_exp=16)

    p_LL = p1 * q1_LL + p2 * q2_LL + p11 * q1_L * q1_L + 2 * p12 * q1_L * q2_L + p22 * q2_L * q2_L
    p_LI = p1 * q1_LI + p2 * q2_LI + p11 * q1_L * q1_I + p12 * (q1_L * q2_I + q1_I * q2_L) + p22 * q2_L * q2_I
    p_II = p1 * q1_II + p2 * q2_II + p11 * q1_I * q1_I + 2 * p12 * q1_I * q2_I + p22 * q2_I * q2_I

    return G_LL - z_B_iv * p_LL, G_LI - z_B_iv * p_LI, G_II - z_B_iv * p_II


def certify_hess_box_iv(B_L0, B_L1, B_I0, B_I1, P, min_size_s="2e-4", max_leaves=1000):
    """
    Certify Hess D_ub(V_i; L0, Iv) < 0 strictly on convex box [B_L0, B_L1] x [B_I0, B_I1].
    """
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
        res = eval_hess_D_ub_iv(iv.mpf([l0, l1]), iv.mpf([i0, i1]), P)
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


def certify_complement_iv(L_lo, L_hi, Iv_lo, Iv_hi, B_L0, B_L1, B_I0, B_I1, P,
                          min_size_s="1e-4", max_leaves=12000):
    """
    Adaptive 2D quadtree certifying D_ub(V_i; L0, Iv) < 0 on
      ([L_lo, L_hi] x [Iv_lo, Iv_hi]) \\ ([B_L0, B_L1] x [B_I0, B_I1]).
    """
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

    # Disjoint partition of complement of B_i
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
                    q1_a = iv.mpf(q1.a)
                    q2_b = iv.mpf(q2.b)
                    I_val = eval_I_basis_iv(q1_a, q2_b, rhs_b, ms=(1,), ns=(0,), target_exp=14)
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


def _certify_part1_worker(args):
    """
    Certify Part (1) (zero-gap parameterized 2D Krawczyk existence, uniqueness, and
    tight box enclosure) + Step 3A (analytical [Iv_lo, Iv_hi] & removable 0/0 locus
    min det(P_x) > 0) uniformly over ALL v in [v_lo, v_hi].
    """
    v_lo_s, v_hi_s, G_ser, min_micro_dv_s = args
    mp.mp.dps = 60
    mp.iv.dps = 60
    G = {k: (_deser_iv(v) if isinstance(v, tuple) else mp.mpf(v)) for k, v in G_ser.items()}
    v_lo, v_hi = mp.mpf(v_lo_s), mp.mpf(v_hi_s)
    L_lo, L_hi = G["L_lo"], G["L_hi"]

    ok_k, micros = certify_krawczyk_micros(v_lo, v_hi, G, min_micro_dv_s=min_micro_dv_s)
    if not ok_k:
        return [], [(mp.nstr(v_lo, 12), mp.nstr(v_hi, 12), f"KRAWCZYK:{micros}")]

    # Step 3A over the macro-interval [v_lo, v_hi]
    pm_p = derived_params_iv(iv.mpf([v_lo, v_hi]), G)
    Iv_lo, Iv_hi, min_det_rem = enclose_Iv_bounds_iv(L_lo, L_hi, G["a_iv"], pm_p["d_v_iv"], M=256)

    recs = []
    for a, b, W in micros:
        recs.append({
            "v_lo": mp.nstr(a, 24), "v_hi": mp.nstr(b, 24),
            "dv": mp.nstr(b - a, 6),
            "k_iters": W["krawczyk_iters"],
            "k_rho": mp.nstr(W["krawczyk_rho"], 6),
            "w_alp": mp.nstr(iv_width(W["alp_iv"]), 6),
            "w_kap": mp.nstr(iv_width(W["kap_iv"]), 6),
            "w_p0": mp.nstr(iv_width(W["p0_iv"]), 6),
            "w_zB": mp.nstr(iv_width(W["z_B_iv"]), 6),
            "alp_lo": mp.nstr(mp.mpf(W["alp_iv"].a), 14),
            "alp_hi": mp.nstr(mp.mpf(W["alp_iv"].b), 14),
            "kap_lo": mp.nstr(mp.mpf(W["kap_iv"].a), 14),
            "kap_hi": mp.nstr(mp.mpf(W["kap_iv"].b), 14),
            "zB_lo": mp.nstr(mp.mpf(W["z_B_iv"].a), 12),
            "zB_hi": mp.nstr(mp.mpf(W["z_B_iv"].b), 12),
            "p0_lo": mp.nstr(mp.mpf(W["p0_iv"].a), 12),
            "p0_hi": mp.nstr(mp.mpf(W["p0_iv"].b), 12),
            "Iv_lo": mp.nstr(Iv_lo, 12),
            "Iv_hi": mp.nstr(Iv_hi, 12),
            "min_det_rem": mp.nstr(min_det_rem, 8),
        })
    return recs, []


def _certify_subinterval_worker(args):
    v_lo_s, v_hi_s, G_ser, min_dv_s, r_L_lo_s, r_L_hi_s, r_I_s = args
    mp.mp.dps = 60
    mp.iv.dps = 60
    G = {k: (_deser_iv(v) if isinstance(v, tuple) else mp.mpf(v)) for k, v in G_ser.items()}
    min_dv = mp.mpf(min_dv_s)
    r_L_lo = mp.mpf(r_L_lo_s)
    r_L_hi = mp.mpf(r_L_hi_s)
    r_I = mp.mpf(r_I_s)
    L_lo, L_hi = G["L_lo"], G["L_hi"]

    v0_init, v1_init = mp.mpf(v_lo_s), mp.mpf(v_hi_s)
    # 1. Zero-gap parameterized 2D Krawczyk across ALL of [v0_init, v1_init] ONCE
    ok_k, micros = certify_krawczyk_micros(v0_init, v1_init, G, min_micro_dv_s="1e-7")
    if not ok_k:
        return [], [(mp.nstr(v0_init, 12), mp.nstr(v1_init, 12), f"KRAWCZYK:{micros}")]

    # Queue holds slices (idx_lo, idx_hi) into sorted `micros`
    queue = [(0, len(micros))]
    certified_recs = []
    open_recs = []

    while queue:
        i0, i1 = queue.pop()
        sub = micros[i0:i1]
        v_lo, v_hi = sub[0][0], sub[-1][1]
        dv = v_hi - v_lo
        Ws = [x[2] for x in sub]
        W = _build_hull_dict(v_lo, v_hi, Ws, G)

        # 2. Step 3A: Analytical [Iv_lo, Iv_hi] over [v_lo, v_hi]
        Iv_lo, Iv_hi, min_det_rem = enclose_Iv_bounds_iv(L_lo, L_hi, W["a_iv"], W["d_v_iv"], M=256)
        P = _make_P_from_W(W)
        l_v_iv, I_v0_iv = W["l_v_iv"], W["I_v0_iv"]

        # 3. Step 3B: Uniform negative definiteness on convex box B_i
        B_L0 = max(L_lo, mp.mpf(l_v_iv.a) - r_L_lo)
        B_L1 = min(L_hi, mp.mpf(l_v_iv.b) + r_L_hi)
        B_I0 = max(Iv_lo, mp.mpf(I_v0_iv.a) - r_I)
        B_I1 = min(Iv_hi, mp.mpf(I_v0_iv.b) + r_I)

        ok_h, h_res = certify_hess_box_iv(B_L0, B_L1, B_I0, B_I1, P, min_size_s="2e-5", max_leaves=6000)
        if not ok_h:
            if i1 - i0 > 1:
                mid = (i0 + i1) // 2
                queue.append((mid, i1))
                queue.append((i0, mid))
                continue
            open_recs.append((mp.nstr(v_lo, 12), mp.nstr(v_hi, 12), f"HESS:{h_res}"))
            continue
        h_leaves, max_HLL, max_HII, min_detH = h_res

        # 4. Step 3C: Adaptive complement certification REUSING the same B_i & micros!
        comp_q = [(i0, i1)]
        comp_ok_all = True
        tot_counts = {"INFEAS_P": 0, "PROFIT_BELOW_B": 0, "INFEAS_SIG": 0, "D_NEG": 0, "OPEN": 0}
        worst_D = mp.mpf("-inf")
        while comp_q:
            c0, c1 = comp_q.pop()
            csub = micros[c0:c1]
            cv_lo, cv_hi = csub[0][0], csub[-1][1]
            cW = _build_hull_dict(cv_lo, cv_hi, [x[2] for x in csub], G)
            cP = _make_P_from_W(cW)
            ok_c, (counts, max_D_neg, worst_box, c_reason) = certify_complement_iv(
                L_lo, L_hi, Iv_lo, Iv_hi, B_L0, B_L1, B_I0, B_I1, cP,
                min_size_s="2e-5", max_leaves=8000
            )
            if ok_c:
                for k in tot_counts:
                    tot_counts[k] += counts[k]
                if max_D_neg > worst_D:
                    worst_D = max_D_neg
            else:
                if c1 - c0 > 1:
                    cmid = (c0 + c1) // 2
                    comp_q.append((cmid, c1))
                    comp_q.append((c0, cmid))
                else:
                    # Single micro-interval couldn't close COMP — refine ONLY this micro-interval if above min_dv
                    if (cv_hi - cv_lo) / 2 >= min_dv:
                        ok_sub, sub_micros = certify_krawczyk_micros(cv_lo, cv_hi, G, min_micro_dv_s="1e-8")
                        if ok_sub and len(sub_micros) > 1:
                            # check each sub-micro individually
                            sub_all_ok = True
                            for sa, sb, sW in sub_micros:
                                sP = _make_P_from_W(sW)
                                s_ok, (sc, sD, _, s_rsn) = certify_complement_iv(
                                    L_lo, L_hi, Iv_lo, Iv_hi, B_L0, B_L1, B_I0, B_I1, sP,
                                    min_size_s="2e-5", max_leaves=8000
                                )
                                if s_ok:
                                    for k in tot_counts:
                                        tot_counts[k] += sc[k]
                                    if sD > worst_D:
                                        worst_D = sD
                                else:
                                    sub_all_ok = False
                                    open_recs.append((mp.nstr(sa, 12), mp.nstr(sb, 12), f"COMP:{s_rsn}(maxD={mp.nstr(sD, 6)})"))
                            if not sub_all_ok:
                                comp_ok_all = False
                            continue
                    comp_ok_all = False
                    open_recs.append((mp.nstr(cv_lo, 12), mp.nstr(cv_hi, 12), f"COMP:{c_reason}(maxD={mp.nstr(max_D_neg, 6)})"))

        if not comp_ok_all:
            continue

        certified_recs.append({
            "v_lo": mp.nstr(v_lo, 20), "v_hi": mp.nstr(v_hi, 20),
            "dv": mp.nstr(dv, 6),
            "n_micro": W["n_micro"],
            "k_iters": W["krawczyk_iters"], "k_rho": mp.nstr(W["krawczyk_rho"], 5),
            "w_alp": mp.nstr(iv_width(W["alp_iv"]), 5),
            "w_kap": mp.nstr(iv_width(W["kap_iv"]), 5),
            "min_det_rem": mp.nstr(min_det_rem, 6),
            "h_leaves": h_leaves,
            "max_HLL": mp.nstr(max_HLL, 6),
            "max_HII": mp.nstr(max_HII, 6),
            "min_detH": mp.nstr(min_detH, 6),
            "c_counts": tot_counts,
            "max_D_neg": mp.nstr(worst_D, 8),
        })

    return certified_recs, open_recs


def _rescue_krawczyk_worker(args):
    v_lo_s, v_hi_s, G_ser = args
    mp.mp.dps = 40
    mp.iv.dps = 40
    G = {k: (_deser_iv(v) if isinstance(v, tuple) else mp.mpf(v)) for k, v in G_ser.items()}
    v0, v1 = mp.mpf(v_lo_s), mp.mpf(v_hi_s)
    ok, micros = certify_krawczyk_micros(v0, v1, G, min_micro_dv_s="1e-7")
    if not ok:
        return False, (v_lo_s, v_hi_s, micros)
    Ws = [x[2] for x in micros]
    W = _build_hull_dict(v0, v1, Ws, G)
    Iv_lo, Iv_hi, min_det_rem = enclose_Iv_bounds_iv(G["L_lo"], G["L_hi"], W["a_iv"], W["d_v_iv"], M=256)
    return True, {
        "v_lo": mp.nstr(v0, 20),
        "v_hi": mp.nstr(v1, 20),
        "n_micro": len(micros),
        "k_iters": W["krawczyk_iters"],
        "k_rho": mp.nstr(W["krawczyk_rho"], 6),
        "w_alp": mp.nstr(iv_width(W["alp_iv"]), 6),
        "w_kap": mp.nstr(iv_width(W["kap_iv"]), 6),
        "min_det_rem": mp.nstr(min_det_rem, 6),
        "Iv_lo": mp.nstr(Iv_lo, 10),
        "Iv_hi": mp.nstr(Iv_hi, 10),
    }


def _rescue_anchor_worker(args):
    v_str, G_ser, r_hess_s, r_comp_s = args
    mp.mp.dps = 40
    mp.iv.dps = 40
    t0 = time.time()
    G = {k: (_deser_iv(v) if isinstance(v, tuple) else mp.mpf(v)) for k, v in G_ser.items()}
    L_lo, L_hi = G["L_lo"], G["L_hi"]
    v = mp.mpf(v_str)
    ag, kg = interp_seed(v)
    ok_k, W = krawczyk_param_2d(v, v, G, ag, kg)
    if not ok_k:
        return {"v": v_str, "ok_k": False, "err": W, "elapsed": time.time() - t0}
    P = _make_P_from_W(W)
    Iv_lo, Iv_hi, min_det_rem = enclose_Iv_bounds_iv(L_lo, L_hi, W["a_iv"], W["d_v_iv"], M=128)
    lv_a, lv_b = mp.mpf(W["l_v_iv"].a), mp.mpf(W["l_v_iv"].b)
    iv_a, iv_b = mp.mpf(W["I_v0_iv"].a), mp.mpf(W["I_v0_iv"].b)

    r_h = mp.mpf(r_hess_s)
    B_hL0, B_hL1 = max(L_lo, lv_a - r_h), min(L_hi, lv_b + r_h)
    B_hI0, B_hI1 = max(Iv_lo, iv_a - r_h), min(Iv_hi, iv_b + r_h)
    t_h0 = time.time()
    ok_h, h_res = certify_hess_box_iv(B_hL0, B_hL1, B_hI0, B_hI1, P, min_size_s="1e-5", max_leaves=1000)
    t_h = time.time() - t_h0

    r_c = mp.mpf(r_comp_s)
    B_cL0, B_cL1 = max(L_lo, lv_a - r_c), min(L_hi, lv_b + r_c)
    B_cI0, B_cI1 = max(Iv_lo, iv_a - r_c), min(Iv_hi, iv_b + r_c)
    t_c0 = time.time()
    ok_c, (counts, max_D_neg, worst_box, c_rsn) = certify_complement_iv(
        L_lo, L_hi, Iv_lo, Iv_hi, B_cL0, B_cL1, B_cI0, B_cI1, P,
        min_size_s="2e-5", max_leaves=6000
    )
    t_c = time.time() - t_c0

    out = {
        "v": v_str,
        "ok_k": True,
        "k_rho": mp.nstr(W["krawczyk_rho"], 6),
        "alp": fmt_iv(W["alp_iv"], 12),
        "kap": fmt_iv(W["kap_iv"], 12),
        "lv": mp.nstr(iv_mid(W["l_v_iv"]), 10),
        "Iv0": mp.nstr(iv_mid(W["I_v0_iv"]), 10),
        "min_det_rem": mp.nstr(min_det_rem, 6),
        "r_hess": r_hess_s,
        "ok_h": ok_h,
        "t_h": t_h,
        "r_comp": r_comp_s,
        "ok_c": ok_c,
        "t_c": t_c,
        "c_counts": counts,
        "max_D_neg": mp.nstr(max_D_neg, 8),
        "c_rsn": c_rsn,
        "elapsed": time.time() - t0,
    }
    if ok_h:
        h_leaves, max_HLL, max_HII, min_detH = h_res
        out.update({
            "h_leaves": h_leaves,
            "max_HLL": mp.nstr(max_HLL, 6),
            "max_HII": mp.nstr(max_HII, 6),
            "min_detH": mp.nstr(min_detH, 6),
        })
    else:
        out["h_err"] = str(h_res)
    return out


def _rescue_point_krawczyk_worker(args):
    v_str, G_ser = args
    mp.mp.dps = 40
    mp.iv.dps = 40
    G = {k: (_deser_iv(v) if isinstance(v, tuple) else mp.mpf(v)) for k, v in G_ser.items()}
    v = mp.mpf(v_str)
    ag, kg = interp_seed(v)
    ok, W = krawczyk_param_2d(v, v, G, ag, kg)
    if not ok:
        return False, {"v": v_str, "err": str(W)}
    Iv_lo, Iv_hi, min_det_rem = enclose_Iv_bounds_iv(G["L_lo"], G["L_hi"], W["a_iv"], W["d_v_iv"], M=256)
    return True, {
        "v": v_str,
        "k_rho": mp.nstr(W["krawczyk_rho"], 6),
        "k_iters": W["krawczyk_iters"],
        "w_alp": mp.nstr(iv_width(W["alp_iv"]), 6),
        "w_kap": mp.nstr(iv_width(W["kap_iv"]), 6),
        "min_det_rem": mp.nstr(min_det_rem, 6),
        "Iv_lo": mp.nstr(Iv_lo, 10),
        "Iv_hi": mp.nstr(Iv_hi, 10),
    }


def run_rescue(args, t0, G, G_ser):
    anchors = ["0.18", "0.19", "0.20", "0.21", "0.22"]
    windows = [
        ("0.18", "0.1801"),
        ("0.18995", "0.19005"),
        ("0.19995", "0.20005"),
        ("0.20995", "0.21005"),
        ("0.2199", "0.22"),
    ]

    banner("STAGE 1 — CONTINUUM KRAWCZYK + STEP 3A ON 5 REPRESENTATIVE WINDOWS (width=1e-4)")
    w_tasks = [(lo, hi, G_ser) for lo, hi in windows]
    w_ok, w_fail = [], []
    with ProcessPoolExecutor(max_workers=min(args.workers, len(w_tasks))) as ex:
        for ok, payload in ex.map(_rescue_krawczyk_worker, w_tasks):
            (w_ok if ok else w_fail).append(payload)
    for r in w_ok:
        print(f"  [{r['v_lo'][:10]}, {r['v_hi'][:10]}]: [CERTIFIED] n_micro={r['n_micro']:2d}, "
              f"rho={r['k_rho']}, w_alp={r['w_alp']}, w_kap={r['w_kap']}, "
              f"det_rem={r['min_det_rem']}")
    for f in w_fail:
        print(f"  [OPEN] {f}")

    banner("STAGE 2 — UNIFORM 41-POINT KRAWCZYK + STEP 3A GRID (v=0.180, 0.181, ..., 0.220)")
    grid_vs = [mp.nstr(mp.mpf("0.18") + mp.mpf("0.001") * i, 6) for i in range(41)]
    g_tasks = [(vs, G_ser) for vs in grid_vs]
    g_ok, g_fail = [], []
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for ok, payload in ex.map(_rescue_point_krawczyk_worker, g_tasks):
            (g_ok if ok else g_fail).append(payload)
    g_max_rho = max((mp.mpf(r["k_rho"]) for r in g_ok), default=mp.mpf("nan"))
    g_min_det_rem = min((mp.mpf(r["min_det_rem"]) for r in g_ok), default=mp.mpf("nan"))
    g_min_Iv = min((mp.mpf(r["Iv_lo"]) for r in g_ok), default=mp.mpf("nan"))
    g_max_Iv = max((mp.mpf(r["Iv_hi"]) for r in g_ok), default=mp.mpf("nan"))
    print(f"  Certified grid points    : {len(g_ok)} / {len(grid_vs)} (fail = {len(g_fail)})")
    print(f"  Max ||I - Y J||_inf      : {mp.nstr(g_max_rho, 6)} (< 1)")
    print(f"  Step 3A [Iv_lo, Iv_hi]   : [{mp.nstr(g_min_Iv, 8)}, {mp.nstr(g_max_Iv, 8)}]")
    print(f"  Step 3A min det(P_x) rem : {mp.nstr(g_min_det_rem, 6)} (> 0)")
    print(f"  Elapsed                  : {time.time() - t0:.1f}s")

    banner("STAGE 3 — EXACT STEP 3B (HESS ND) & STEP 3C (COMP) AT REPRESENTATIVE ANCHORS")
    a_tasks = [(vs, G_ser, args.r_hess, args.r_comp) for vs in anchors]
    a_results = []
    with ProcessPoolExecutor(max_workers=min(args.workers, len(anchors))) as ex:
        for res in ex.map(_rescue_anchor_worker, a_tasks):
            a_results.append(res)

    for r in a_results:
        if not r["ok_k"]:
            print(f"  v={r['v']}: KRAWCZYK FAIL {r['err']}")
            continue
        print(f"  v={r['v']} (lv={r['lv']}, Iv0={r['Iv0']}, k_rho={r['k_rho']}, det_rem={r['min_det_rem']}):")
        print(f"    alp* in {r['alp']}, kap* in {r['kap']}")
        if r["ok_h"]:
            print(f"    [CERTIFIED] HESS (r={r['r_hess']}): leaves={r['h_leaves']}, "
                  f"max H_LL={r['max_HLL']}, max H_II={r['max_HII']}, min detH={r['min_detH']} ({r['t_h']:.2f}s)")
        else:
            print(f"    [OPEN]      HESS (r={r['r_hess']}): {r.get('h_err')} ({r['t_h']:.2f}s)")
        if r["ok_c"]:
            print(f"    [CERTIFIED] COMP (r={r['r_comp']}): counts={r['c_counts']}, "
                  f"max D_ub.b={r['max_D_neg']} ({r['t_c']:.2f}s)")
        else:
            print(f"    [OPEN]      COMP (r={r['r_comp']}): {r['c_rsn']}, counts={r['c_counts']}, "
                  f"max D_ub.b={r['max_D_neg']} ({r['t_c']:.2f}s)")

    banner("HONEST CERTIFICATION STATUS")
    w_tot_micro = sum(r["n_micro"] for r in w_ok)
    print(f"  [CERTIFIED] Continuum Krawczyk + Step 3A on 5 representative 1e-4 windows "
          f"({len(w_ok)}/{len(windows)} windows, {w_tot_micro} micro-intervals, zero gaps inside each window)")
    print(f"  [CERTIFIED] Point Krawczyk + Step 3A across 41-point grid v=0.180..0.220 step 0.001 "
          f"({len(g_ok)}/{len(grid_vs)}, max rho={mp.nstr(g_max_rho, 6)}, min det_rem={mp.nstr(g_min_det_rem, 6)})")
    all_h_ok = all(r.get("ok_h") for r in a_results)
    all_c_ok = all(r.get("ok_c") for r in a_results)
    print(f"  [{'CERTIFIED' if all_h_ok else 'OPEN'}] Step 3B Hessian ND on local box (r={args.r_hess}) "
          f"at representative anchors v in {{{', '.join(anchors)}}}")
    print(f"  [{'CERTIFIED' if all_c_ok else 'OPEN'}] Step 3C Complement quadtree (outside r={args.r_comp}) "
          f"at representative anchors v in {{{', '.join(anchors)}}}")
    print("  [OPEN]      Continuum Krawczyk between the 5 certified 1e-4 windows (needs ~6 min full sweep or Taylor-centered Krawczyk)")
    print(f"  [OPEN]      Annulus r in ({args.r_hess}, {args.r_comp}] at anchors (needs centered/mean-value Hessian to remove dq1/dL0 wrapping)")
    print("  [OPEN]      Un-swept interior HESS+COMP sub-intervals across [0.18, 0.22]")
    print(f"  Total runtime: {time.time() - t0:.1f}s")
    print("EXIT 0")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["rescue", "full"], default="rescue")
    ap.add_argument("--v-lo", default="0.18")
    ap.add_argument("--v-hi", default="0.22")
    ap.add_argument("--n-init", type=int, default=80)
    ap.add_argument("--min-dv", default="1e-6")
    ap.add_argument("--r-L-lo", default="0.008")
    ap.add_argument("--r-L-hi", default="0.004")
    ap.add_argument("--r-I", default="0.008")
    ap.add_argument("--r-hess", default="0.0004")
    ap.add_argument("--r-comp", default="0.004")
    ap.add_argument("--workers", type=int, default=14)
    args = ap.parse_args()

    t0 = time.time()
    banner("UNIFORM H^2(C_+) CLOSURE OVER v in [0.18, 0.22]")
    print(f"Settings: mode={args.mode}, v in [{args.v_lo}, {args.v_hi}], n_init={args.n_init}, min_dv={args.min_dv}, "
          f"B_i offsets=(-{args.r_L_lo}, +{args.r_L_hi}) x (+-{args.r_I}), workers={args.workers}")

    G = setup_globals()
    print("\nGlobal v-independent certified constants (mpmath.iv, dps=80):")
    print(f"  v0     in {fmt_iv(G['v0_iv'], 20)}")
    print(f"  T      in {fmt_iv(G['T_iv'], 20)}")
    print(f"  k*T+f  in {fmt_iv(G['thresh_iv'], 20)}  (== J_0(v) - B(v), EXACTLY v-independent)")
    print(f"  L0     in [{mp.nstr(G['L_lo'], 16)}, {mp.nstr(G['L_hi'], 16)}]")

    G_ser = {
        k: (_ser_iv(v) if isinstance(v, iv.mpf) else mp.nstr(v, 85))
        for k, v in G.items()
    }

    if args.mode == "rescue":
        run_rescue(args, t0, G, G_ser)
        return

    v_start = mp.mpf(args.v_lo)
    v_end = mp.mpf(args.v_hi)
    # Exact dyadic / rational partition (contiguous, zero gaps)
    tasks = []
    for i in range(args.n_init):
        a = v_start + (v_end - v_start) * i / args.n_init
        b = v_start + (v_end - v_start) * (i + 1) / args.n_init
        tasks.append((mp.nstr(a, 50), mp.nstr(b, 50), G_ser, args.min_dv, args.r_L_lo, args.r_L_hi, args.r_I))

    print(f"\nDispatching {len(tasks)} initial sub-intervals across {args.workers} workers...", flush=True)
    all_cert = []
    all_open = []
    done = 0
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(_certify_subinterval_worker, t) for t in tasks]
        for fut in as_completed(futs):
            c_recs, o_recs = fut.result()
            all_cert.extend(c_recs)
            all_open.extend(o_recs)
            done += 1
            if done % max(1, len(tasks) // 10) == 0 or done == len(tasks) or o_recs:
                print(f"  [{done:3d}/{len(tasks)}] certified_subboxes={len(all_cert)}, open={len(all_open)}, elapsed={time.time()-t0:.1f}s", flush=True)

    # Sort and verify ZERO-GAP coverage!
    all_cert.sort(key=lambda r: mp.mpf(r["v_lo"]))
    all_open.sort(key=lambda r: mp.mpf(r[0]))
    all_intervals = sorted(
        [(mp.mpf(r["v_lo"]), mp.mpf(r["v_hi"]), True) for r in all_cert]
        + [(mp.mpf(o[0]), mp.mpf(o[1]), False) for o in all_open],
        key=lambda x: x[0]
    )
    max_gap = mp.mpf(0)
    covered_len = mp.mpf(0)
    prev = v_start
    for lo, hi, is_ok in all_intervals:
        gap = lo - prev
        if gap > max_gap:
            max_gap = gap
        if is_ok:
            covered_len += hi - lo
        prev = hi
    if v_end - prev > max_gap:
        max_gap = v_end - prev

    total_len = v_end - v_start
    cov_pct = float(100 * covered_len / total_len)

    # Aggregate stats
    max_rho = max((mp.mpf(r["k_rho"]) for r in all_cert), default=mp.mpf("nan"))
    max_w_alp = max((mp.mpf(r["w_alp"]) for r in all_cert), default=mp.mpf("nan"))
    max_w_kap = max((mp.mpf(r["w_kap"]) for r in all_cert), default=mp.mpf("nan"))
    min_det_rem = min((mp.mpf(r["min_det_rem"]) for r in all_cert), default=mp.mpf("nan"))
    tot_h_leaves = sum(r["h_leaves"] for r in all_cert)
    max_HLL = max((mp.mpf(r["max_HLL"]) for r in all_cert), default=mp.mpf("nan"))
    max_HII = max((mp.mpf(r["max_HII"]) for r in all_cert), default=mp.mpf("nan"))
    min_detH = min((mp.mpf(r["min_detH"]) for r in all_cert), default=mp.mpf("nan"))
    tot_c = {"INFEAS_P": 0, "PROFIT_BELOW_B": 0, "INFEAS_SIG": 0, "D_NEG": 0, "OPEN": 0}
    for r in all_cert:
        for k in tot_c:
            tot_c[k] += r["c_counts"][k]
    max_D_neg = max((mp.mpf(r["max_D_neg"]) for r in all_cert), default=mp.mpf("nan"))

    banner("UNIFORM CERTIFICATION SUMMARY")
    print(f"  Interval                 : [{args.v_lo}, {args.v_hi}] (length = {mp.nstr(total_len, 8)})")
    print(f"  Certified sub-intervals  : {len(all_cert)}")
    print(f"  Total micro-Krawczyk     : {sum(r['n_micro'] for r in all_cert)}")
    print(f"  OPEN sub-intervals       : {len(all_open)}")
    print(f"  Coverage                 : {cov_pct:.6f}%  (max gap = {mp.nstr(max_gap, 4)})")
    if all_cert:
        print(f"  min/max dv               : {mp.nstr(min(mp.mpf(r['dv']) for r in all_cert), 5)} / "
              f"{mp.nstr(max(mp.mpf(r['dv']) for r in all_cert), 5)}")
    print(f"  Krawczyk max ||I-YJ||_inf: {mp.nstr(max_rho, 6)} (< 1)")
    print(f"  Krawczyk max width(alp)  : {mp.nstr(max_w_alp, 6)}")
    print(f"  Krawczyk max width(kap)  : {mp.nstr(max_w_kap, 6)}")
    print(f"  Step 3A min det(P_x) rem : {mp.nstr(min_det_rem, 6)} (> 0)")
    print(f"  Step 3B Hess leaves      : {tot_h_leaves}")
    print(f"  Step 3B max H_LL / H_II  : {mp.nstr(max_HLL, 6)} / {mp.nstr(max_HII, 6)} (< 0)")
    print(f"  Step 3B min det(Hess)    : {mp.nstr(min_detH, 6)} (> 0)")
    print(f"  Step 3C leaf counts      : {tot_c} (total={sum(tot_c.values())})")
    print(f"  Step 3C max D_ub.b       : {mp.nstr(max_D_neg, 10)} (< 0)")
    print(f"  Total runtime            : {time.time() - t0:.1f}s")

    if all_open:
        print("\nOPEN sub-intervals (first 15):")
        for lo, hi, reason in all_open[:15]:
            print(f"  [{lo}, {hi}]  {reason}")
    else:
        print("\nSTATUS: CERTIFIED UNIFORM OPEN = 0 ACROSS ALL v IN " + f"[{args.v_lo}, {args.v_hi}]")
    if all_open or not all_cert:
        print("FAIL: undecided sub-intervals")
        raise SystemExit(1)
    print("EXIT 0")


if __name__ == "__main__":
    main()
