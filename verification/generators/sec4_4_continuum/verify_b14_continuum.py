"""
verify_b14_continuum.py: B14 continuum bound.

Upgrades the 7 discrete dual storage certificates (B = 4.80..9.00) to a
genuine 2D outward-rounded mpmath.iv branch-and-bound continuum proof across
ALL of B in [4.7434165, 9.00] and ALL V in (0, inf) simultaneously.

Benchmark: sigma = 1, Sigma = 1, a = 0.25, k = 0.1, 2k = 0.2,
           B_cap = sqrt(22.5) ~ 4.743416490252569,
           B_crit ~ 9.0164302058687536 (verify_b14_above480.py).

Precision: iv.dps = 50, mp.dps = 60 (outward-rounded interval arithmetic).

Proof architecture (ZERO unresolved cells, ZERO gaps in (B, V)):
  [P0] Global constants, B_min > B_cap, and B-independent strict concavity
       H_int''(V) < 0 on [2k, 0.50] (plus H_low''(V, B) = -4k g_lo Sigma / V^3 < 0
       analytically for all V > 0, B > 0).
  [P1] Direct C^1 concave splice across ALL of B in [4.7434165, 8.50]:
         G_B'(V) = g_lo(B)                 on (0, 2k],
                 = gamma_exact(V, B)       on (2k, V_dip(B)],
                 = g_R(B)                  on (V_dip(B), inf),
       where g_R(B) = gamma_exact(V_dip(B), B).
       On every adaptive subinterval I_j = [B_a, B_b]:
         - Certifies bitangent (V_-, V_+, lam, tgt) with tau_B < V_- < 2k < V_+
           and exact envelope-theorem monotonicity (lam' < 0, tgt' > 0, V_+' > 0, V_-' < 0).
         - Certifies V_+(B_b) < vd_lo <= V_dip(B) <= vd_hi (exact monotonicity:
           d/dB gamma_exact' > 0 => V_dip'(B) < 0) and g_R(B) >= g_R(B_b) > 0.
         - 2D B&B certifies gamma_exact'(V, B) < 0 on I_j x [2k, vd_lo] and
           gamma_exact''(V, B) > 0 on I_j x [vd_lo, vd_hi] (strict decrease on ALL
           of [2k, V_dip(B)] with NO excluded epsilon neighborhood).
         - Region I+IIa (0, 2k]: R = H_low <= L_B(V) identically; E(2k, B) <= -L_{B_a}(2k) < 0.
         - Region IIb+IIc (2k, V_dip(B)]: R = H_int <= L_B(V) identically (unique contact V_+(B)).
         - Region III [V_dip(B), inf): uniform analytic tail cutoff V >= V_cut(I_j)
           plus 2D outward-rounded mpmath.iv B&B on I_j x [vd_lo, V_cut(I_j)] using
           the exact zero-wrapping lower bound L_B(V) >= L_{B_b}(V).
  [P2] Linear-bridge C^1 concave splice across ALL of B in [8.50, 9.00]:
         G_B'(V) = g_lo(B)                 on (0, 2k],
                 = g_lin(V, B)             on (2k, V_+(B)],
                 = g_vp(B)                 on (V_+(B), inf),
       where g_vp(B) = gamma_exact(V_+(B), B) and g_lin interpolates linearly
       from g_lo(B) at 2k to g_vp(B) at V_+(B).
       On every adaptive subinterval I_j = [B_a, B_b]:
         - Certifies bitangent validity & monotonicity, and 0 < g_vp(B) < g_lo(B).
         - Region I+IIa (0, 2k]: R = H_low <= L_B(V) identically; E(2k, B) <= -L_{B_a}(2k) < 0.
         - Left bridge bulk I_j x [2k, V_+(B_a) - eps]: 2D B&B with exact L_B(V) >= L_{B_a}(V).
         - Left MVT/Taylor strip I_j x [V_+(B_a) - eps, V_+(B)]: excess / (L_B - H_int) < 1.
         - Right MVT/Taylor strip I_j x [V_+(B), V_+(B_b) + eps]: excess / (L_B - H_int) < 1.
         - Right tail bulk I_j x [V_+(B_b) + eps, V_cut(I_j)]: 2D B&B with exact L_B(V) >= L_{B_b}(V).
         - Uniform analytic tail V >= V_cut(I_j): E <= -1 < 0.
       Exact partition identity: every (B, V) in [4.7434165, 9.00] x (0, inf) is covered.

Run:
    python3 verify_b14_continuum.py > verify_b14_continuum.out
"""

import time
from mpmath import iv, mp

iv.dps = 50
mp.dps = 60

ASSERTION_COUNT = 0


def check(cond, msg):
    global ASSERTION_COUNT
    ASSERTION_COUNT += 1
    if not cond:
        raise AssertionError(f"ASSERTION #{ASSERTION_COUNT} FAILED: {msg}")


# ---------------------------------------------------------------------------
# Benchmark Constants & Exact Interval Branch Helpers
# ---------------------------------------------------------------------------

SIGMA = iv.mpf("1")
BIG_SIGMA = iv.mpf("1")
A_COEF = iv.mpf("0.25")
K_COEF = iv.mpf("0.1")
TWO_K = iv.mpf("0.2")
V_MAX = BIG_SIGMA / (iv.mpf(2) * A_COEF)  # = 2.0


def bmax_of(B):
    return SIGMA**2 / B


def g_lo_of(B):
    return SIGMA**2 / (iv.mpf(4) * K_COEF * B)


def tau_B_of(B):
    return BIG_SIGMA / (iv.mpf(2) * A_COEF + iv.mpf(2) * K_COEF * (B / SIGMA) ** 2)


def _hull(a, b):
    return iv.mpf([min(a.a, b.a), max(a.b, b.b)])


def H_low_iv(V, B):
    A = BIG_SIGMA - iv.mpf(2) * A_COEF * V
    return g_lo_of(B) * (iv.mpf(1) - TWO_K / V) * A


def H_low_p_iv(V, B):
    g_lo = g_lo_of(B)
    return -iv.mpf(2) * A_COEF * g_lo + TWO_K * g_lo * BIG_SIGMA / (V**2)


def H_low_pp_iv(V, B):
    return -iv.mpf(4) * K_COEF * g_lo_of(B) * BIG_SIGMA / (V**3)


def H_int_iv(V):
    A = BIG_SIGMA - iv.mpf(2) * A_COEF * V
    d = iv.sqrt(TWO_K / V)
    return SIGMA * iv.sqrt(A) * (iv.mpf(1) - d)


def H_int_p_iv(V):
    A = BIG_SIGMA - iv.mpf(2) * A_COEF * V
    sqA = iv.sqrt(A)
    d = iv.sqrt(TWO_K / V)
    return -A_COEF * SIGMA * (iv.mpf(1) - d) / sqA + (SIGMA * sqA * d) / (iv.mpf(2) * V)


def H_int_pp_iv(V):
    A = BIG_SIGMA - iv.mpf(2) * A_COEF * V
    sqA = iv.sqrt(A)
    d = iv.sqrt(TWO_K / V)
    return SIGMA * (
        (-A_COEF**2 / (A * sqA)) * (iv.mpf(1) - d)
        + iv.mpf(2) * (-A_COEF / sqA) * (d / (iv.mpf(2) * V))
        + sqA * (-iv.mpf(3) * d / (iv.mpf(4) * V**2))
    )


def q_int_iv(V):
    A = BIG_SIGMA - iv.mpf(2) * A_COEF * V
    d = iv.sqrt(TWO_K / V)
    return SIGMA * (iv.mpf(1) - d) / (iv.mpf(2) * iv.sqrt(A))


def q_int_p_iv(V):
    A = BIG_SIGMA - iv.mpf(2) * A_COEF * V
    sqA = iv.sqrt(A)
    d = iv.sqrt(TWO_K / V)
    return (SIGMA / iv.mpf(2)) * (
        d / (iv.mpf(2) * V * sqA) + A_COEF * (iv.mpf(1) - d) / (A * sqA)
    )


def q_int_pp_iv(V):
    """Exact second derivative of q_int(V) = sigma*(1 - sqrt(2k/V)) / (2*sqrt(Sigma - 2aV))."""
    A = BIG_SIGMA - iv.mpf(2) * A_COEF * V
    sqA = iv.sqrt(A)
    d = iv.sqrt(TWO_K / V)
    # Write q = (s/2) * f(V) * h(V), f = 1 - d, h = A^(-1/2)
    f = iv.mpf(1) - d
    fp = d / (iv.mpf(2) * V)
    fpp = -iv.mpf(3) * d / (iv.mpf(4) * V**2)
    h = iv.mpf(1) / sqA
    hp = A_COEF / (A * sqA)
    hpp = iv.mpf(3) * A_COEF**2 / (A**2 * sqA)
    return (SIGMA / iv.mpf(2)) * (fpp * h + iv.mpf(2) * fp * hp + f * hpp)


def g_exact_int_iv(V, B):
    return q_int_iv(V) + bmax_of(B) / (iv.mpf(2) * V)


def g_exact_int_p_iv(V, B):
    return q_int_p_iv(V) - bmax_of(B) / (iv.mpf(2) * V**2)


def g_exact_int_pp_iv(V, B):
    return q_int_pp_iv(V) + bmax_of(B) / (V**3)


def _psi_int_iv(V, gamma, B):
    d = iv.sqrt(TWO_K / V)
    qt = gamma - bmax_of(B) / (iv.mpf(2) * V)
    return (SIGMA**2 * (iv.mpf(1) - d) ** 2) / (iv.mpf(4) * qt)


def _psi_int_bdry_iv(V, gamma):
    d = iv.sqrt(TWO_K / V)
    return (SIGMA**2 / (iv.mpf(4) * gamma)) * (iv.mpf(1) - d) / (iv.mpf(1) + d)


def Psi_bmax_iv(V, gamma, B):
    """Exact outward-rounded Psi_{gamma, beta}(V) when beta = sigma^2 / B."""
    g_lo = g_lo_of(B)
    if V.b <= TWO_K.a:
        if gamma.a >= g_lo.b:
            return iv.mpf(0)
        return SIGMA**2 / (iv.mpf(4) * gamma) - K_COEF * B
    if gamma.a > g_lo.b:
        if V.a >= TWO_K.b:
            return _psi_int_iv(V, gamma, B)
        return _hull(iv.mpf(0), _psi_int_iv(iv.mpf([TWO_K.a, V.b]), gamma, B))
    if gamma.b < g_lo.a:
        Vp = (SIGMA**2 / (iv.mpf(2) * B * gamma * iv.sqrt(TWO_K))) ** 2
        if V.b <= Vp.a:
            return SIGMA**2 / (iv.mpf(4) * gamma) - K_COEF * B
        if V.a >= Vp.b:
            return _psi_int_iv(V, gamma, B)
        return _hull(
            SIGMA**2 / (iv.mpf(4) * gamma) - K_COEF * B,
            _psi_int_iv(iv.mpf([Vp.a, V.b]), gamma, B),
        )
    # Boundary overlap gamma intersects g_lo
    if V.a >= TWO_K.b:
        # Both branches agree smoothly at Vp = 2k; hull handles overlap conservatively
        qt = gamma - bmax_of(B) / (iv.mpf(2) * V)
        check(qt.a > 0, f"qt <= 0 in Psi_bmax_iv overlap: V={V}, gamma={gamma}, B={B}")
        return _hull(_psi_int_bdry_iv(V, gamma), _psi_int_iv(V, gamma, B))
    return _hull(iv.mpf(0), _psi_int_bdry_iv(iv.mpf([TWO_K.a, V.b]), gamma))


def E_bmax_minus_L_iv(V, gamma, B, L_lb):
    """Upper-enclosing evaluation of Psi(V, gamma, B) + (gamma - bmax/(2V))*A(V) - L_lb."""
    A = BIG_SIGMA - iv.mpf(2) * A_COEF * V
    return Psi_bmax_iv(V, gamma, B) + (gamma - bmax_of(B) / (iv.mpf(2) * V)) * A - L_lb


# ---------------------------------------------------------------------------
# Exact Point Bitangent & V_dip Enclosures (verified in mpmath.iv)
# ---------------------------------------------------------------------------

_BT_CACHE = {}
_VD_CACHE = {}


def solve_bitangent_pt(B_mp):
    """Computes and rigorously certifies bitangent (V_-, V_+, lam, tgt) at exact point B_mp."""
    key = mp.nstr(B_mp, 60)
    if key in _BT_CACHE:
        return _BT_CACHE[key]
    B_iv = iv.mpf([mp.nstr(B_mp, 55), mp.nstr(B_mp, 55)])
    s = mp.mpf(1)
    S = mp.mpf(1)
    a = mp.mpf("0.25")
    k = mp.mpf("0.1")
    bmax = s**2 / B_mp
    g_lo = s**2 / (4 * k * B_mp)

    def V_minus_of_lam(lam):
        return mp.sqrt(bmax * S / (2 * (lam + 2 * a * g_lo)))

    def H_low(V):
        return g_lo * (1 - 2 * k / V) * (S - 2 * a * V)

    def H_int(V):
        return s * mp.sqrt(S - 2 * a * V) * (1 - mp.sqrt(2 * k / V))

    def H_int_p(V):
        A = S - 2 * a * V
        sqA = mp.sqrt(A)
        d = mp.sqrt(2 * k / V)
        return -a * s * (1 - d) / sqA + s * sqA * d / (2 * V)

    def H_int_pp(V):
        A = S - 2 * a * V
        sqA = mp.sqrt(A)
        d = mp.sqrt(2 * k / V)
        return s * (
            (-a**2 / (A * sqA)) * (1 - d)
            + 2 * (-a / sqA) * (d / (2 * V))
            + sqA * (-3 * d / (4 * V**2))
        )

    def V_plus_of_lam(lam):
        lo, hi = 2 * k, mp.mpf("1.5")
        v = mp.mpf("0.23")
        for _ in range(30):
            fv = H_int_p(v) - lam
            if fv > 0:
                lo = max(lo, v)
            else:
                hi = min(hi, v)
            if abs(fv) < mp.mpf("1e-56"):
                return v
            fpv = H_int_pp(v)
            nv = v - fv / fpv
            if not (lo < nv < hi):
                nv = (lo + hi) / 2
            v = nv
        return (lo + hi) / 2

    def gap_and_deriv(lam):
        vm = V_minus_of_lam(lam)
        vp = V_plus_of_lam(lam)
        return (H_int(vp) - lam * vp) - (H_low(vm) - lam * vm), -(vp - vm)

    lam_lo = -2 * a * g_lo + bmax * S / (2 * (2 * k) ** 2)
    lam_hi = H_int_p(2 * k)
    check(lam_hi > lam_lo, f"No upward kink at B={mp.nstr(B_mp, 12)}")
    lo, hi = lam_lo, lam_hi
    lam_m = (lo + hi) / 2
    for _ in range(60):
        gv, gpv = gap_and_deriv(lam_m)
        if gv > 0:
            lo = max(lo, lam_m)
        else:
            hi = min(hi, lam_m)
        if abs(gv) < mp.mpf("1e-55") or (hi - lo) < mp.mpf("1e-55"):
            break
        nlam = lam_m - gv / gpv
        if not (lo < nlam < hi):
            nlam = (lo + hi) / 2
        lam_m = nlam
    vm_m = V_minus_of_lam(lam_m)
    vp_m = V_plus_of_lam(lam_m)

    # Rigorous enclosure by sign changes (no padding of floating-point roots).
    # H_int'' < 0 on [2k, 1/2] (certified in [P0]), so for any lam the sign change of
    # H_int'(V) - lam at the ends of an interval encloses its unique root V_+(lam).
    # V_-(lam) is explicit: V_-^2 = bmax*Sigma / (2 (lam + 2 a g_lo)).
    # The intercept gap G(lam) = max(H_int - lam V) - max(H_low - lam V) has
    # G'(lam) = -(V_+ - V_-) < 0, so G(lam_lo) > 0 > G(lam_hi) encloses its unique root.
    g_lo_B = g_lo_of(B_iv)

    def pt(x):
        t = mp.nstr(x, 58)
        return iv.mpf([t, t])

    def vm_of(lam):
        return iv.sqrt(bmax_of(B_iv) * BIG_SIGMA / (iv.mpf(2) * (lam + iv.mpf(2) * A_COEF * g_lo_B)))

    def vp_of(lam):
        v = V_plus_of_lam(mp.mpf(lam.mid))
        lo, hi = pt(v - mp.mpf("1e-42")), pt(v + mp.mpf("1e-42"))
        check(lo.a > TWO_K.b and hi.b < mp.mpf("0.5"), "V_+ outside certified concavity range")
        check((H_int_p_iv(lo) - lam).a > 0, "no sign change at left end of V_+ bracket")
        check((H_int_p_iv(hi) - lam).b < 0, "no sign change at right end of V_+ bracket")
        return iv.mpf([lo.a, hi.b])

    def gap(lam):
        vm, vp = vm_of(lam), vp_of(lam)
        return (H_int_iv(vp) - lam * vp) - (H_low_iv(vm, B_iv) - lam * vm)

    eps = mp.mpf("1e-30")   # V_+ - V_- is only about 2e-10 at the left end of the B range
    lam_l, lam_r = pt(lam_m - eps), pt(lam_m + eps)
    check(gap(lam_l).a > 0, "no sign change at left end of lam bracket")
    check(gap(lam_r).b < 0, "no sign change at right end of lam bracket")
    lam_iv = iv.mpf([lam_l.a, lam_r.b])
    vm_iv = vm_of(lam_iv)
    vp_iv = iv.mpf([vp_of(lam_r).a, vp_of(lam_l).b])   # V_+ decreases in lam

    check((H_int_p_iv(TWO_K) - H_low_p_iv(TWO_K, B_iv)).a > 0, "Upward kink check failed")
    check(tau_B_of(B_iv).b < vm_iv.a, f"V_- <= tau_B at B={mp.nstr(B_mp, 10)}")
    check(vm_iv.b < TWO_K.a, f"V_- >= 2k at B={mp.nstr(B_mp, 10)}")
    check(vp_iv.a > TWO_K.b, f"V_+ <= 2k at B={mp.nstr(B_mp, 10)}")
    tgt_m = H_low_iv(vm_iv, B_iv) - lam_iv * vm_iv
    tgt_p = H_int_iv(vp_iv) - lam_iv * vp_iv
    check(iv.mpf(0) in (tgt_p - tgt_m), "Bitangent intercept mismatch")
    res = dict(B=B_iv, vm=vm_iv, vp=vp_iv, lam=lam_iv, tgt=_hull(tgt_m, tgt_p))
    _BT_CACHE[key] = res
    return res


def solve_V_dip_pt(B_mp):
    """Computes and rigorously certifies V_dip(B_mp) in mpmath.iv."""
    key = mp.nstr(B_mp, 60)
    if key in _VD_CACHE:
        return _VD_CACHE[key]
    B_iv = iv.mpf([mp.nstr(B_mp, 55), mp.nstr(B_mp, 55)])
    s = mp.mpf(1)
    S = mp.mpf(1)
    a = mp.mpf("0.25")
    k = mp.mpf("0.1")
    beta = s**2 / B_mp

    def gp(V):
        A = S - 2 * a * V
        sqA = mp.sqrt(A)
        d = mp.sqrt(2 * k / V)
        qp = (s / 2) * (d / (2 * V * sqA) + a * (1 - d) / (A * sqA))
        return qp - beta / (2 * V**2)

    lo, hi = mp.mpf("0.205"), mp.mpf("1.5")
    check(gp(lo) < 0 and gp(hi) > 0, f"V_dip bracket failed at B={mp.nstr(B_mp, 10)}")
    for _ in range(200):
        mid = (lo + hi) / 2
        if gp(mid) < 0:
            lo = mid
        else:
            hi = mid
        if (hi - lo) < mp.mpf("1e-55"):
            break
    # gamma_exact'(V, B) changes sign across the bracket and gamma_exact'' > 0 on it,
    # so the bracket contains exactly one zero there.
    lo_s, hi_s = mp.nstr(lo - mp.mpf("1e-40"), 58), mp.nstr(hi + mp.mpf("1e-40"), 58)
    vd_iv = iv.mpf([lo_s, hi_s])
    check(g_exact_int_p_iv(iv.mpf([lo_s, lo_s]), B_iv).b < 0, "g' at left end of V_dip bracket not < 0")
    check(g_exact_int_p_iv(iv.mpf([hi_s, hi_s]), B_iv).a > 0, "g' at right end of V_dip bracket not > 0")
    check(g_exact_int_pp_iv(vd_iv, B_iv).a > 0, "g'' not > 0 on V_dip bracket")
    _VD_CACHE[key] = vd_iv
    return vd_iv


def enclose_bitangent_interval(B_a_mp, B_b_mp):
    """Exact envelope-theorem enclosure of (V_+, lam, tgt) for ALL B in [B_a, B_b]
    with B_a > B_cap.

    Analytic theorem (verified at P0 for all B > B_cap):
      1. H_low'(tau_B(B), B) = (s^2/(2 B S))*(4a^2 - aS/k) + (4ak/S)*B + (2k^2/(s^2 S))*B^3
         has strictly positive derivative in B for all B > 0 (since 4a^2 - aS/k = -2.25 < 0).
         Hence H_low'(tau_B(B), B) > H_low'(2k, B_cap) = H_int'(2k+) > lam(B) = H_low'(V_-(B), B),
         proving tau_B(B) < V_-(B) < 2k < V_+(B) for ALL B > B_cap simultaneously!
      2. Exact envelope theorem (since V_- < 2k < V_+ => H_low(V_-, B) < 0):
           d(lam)/dB = H_low(V_-(B), B) / (B * (V_+(B) - V_-(B))) < 0,
           d(tgt)/dB = -V_+(B) * d(lam)/dB > 0,
           d(V_+)/dB = d(lam)/dB / H_int''(V_+(B)) > 0.
      3. Exact zero-wrapping line monotonicity:
           d/dB L_B(V) = (V - V_+(B)) * d(lam)/dB,
         so L_B(V) >= L_{B_a}(V) for all V <= V_+(B_a) and
            L_B(V) >= L_{B_b}(V) for all V >= V_+(B_b).
    """
    B_iv = iv.mpf([mp.nstr(B_a_mp, 55), mp.nstr(B_b_mp, 55)])
    bt_a = solve_bitangent_pt(B_a_mp)
    bt_b = solve_bitangent_pt(B_b_mp)
    lam_iv = iv.mpf([bt_b["lam"].a, bt_a["lam"].b])
    tgt_iv = iv.mpf([bt_a["tgt"].a, bt_b["tgt"].b])
    vp_iv = iv.mpf([bt_a["vp"].a, bt_b["vp"].b])
    return dict(
        B_iv=B_iv,
        B_a_mp=B_a_mp,
        B_b_mp=B_b_mp,
        bt_a=bt_a,
        bt_b=bt_b,
        lam_iv=lam_iv,
        tgt_iv=tgt_iv,
        vp_iv=vp_iv,
    )


# ---------------------------------------------------------------------------
# Generic 2D Outward-Rounded Branch-and-Bound Helpers
# ---------------------------------------------------------------------------

def bb_1d_neg(func, x_lo, x_hi, max_splits=4000):
    stack = [(iv.mpf(x_lo), iv.mpf(x_hi))]
    splits = 0
    max_val = -iv.inf
    while stack:
        a, b = stack.pop()
        val = func(iv.mpf([a.a, b.b]))
        if val.b < 0:
            if val.b > max_val:
                max_val = val.b
            continue
        if splits >= max_splits:
            return False, max_val, splits
        mid = iv.mpf(((a + b) / iv.mpf(2)).a)
        stack.append((a, mid))
        stack.append((mid, b))
        splits += 1
    return True, max_val, splits


def bb_2d_neg(func, B_lo, B_hi, V_lo, V_hi, max_splits=3000):
    """Adaptive 2D outward-rounded mpmath.iv branch-and-bound proving func(B, V) < 0
    on ALL of [B_lo, B_hi] x [V_lo, V_hi]. Splits wider raw coordinate."""
    stack = [(iv.mpf(B_lo), iv.mpf(B_hi), iv.mpf(V_lo), iv.mpf(V_hi))]
    splits = 0
    max_val = -iv.inf
    while stack:
        b0, b1, v0, v1 = stack.pop()
        B_c = iv.mpf([b0.a, b1.b])
        V_c = iv.mpf([v0.a, v1.b])
        val = func(B_c, V_c)
        if val.b < 0:
            if val.b > max_val:
                max_val = val.b
            continue
        if splits >= max_splits:
            return False, max_val, splits
        if (b1.b - b0.a).b >= (v1.b - v0.a).b:
            mid = iv.mpf(((b0 + b1) / iv.mpf(2)).a)
            stack.append((b0, mid, v0, v1))
            stack.append((mid, b1, v0, v1))
        else:
            mid = iv.mpf(((v0 + v1) / iv.mpf(2)).a)
            stack.append((b0, b1, v0, mid))
            stack.append((b0, b1, mid, v1))
        splits += 1
    return True, max_val, splits


# ---------------------------------------------------------------------------
# [P1] Direct C^1 Concave Splice Verification on Subinterval [B_a, B_b]
# ---------------------------------------------------------------------------

def try_direct_subinterval(B_a_mp, B_b_mp, max_splits=2500):
    enc = enclose_bitangent_interval(B_a_mp, B_b_mp)
    if enc is None:
        return None
    B_iv = enc["B_iv"]
    bt_a, bt_b = enc["bt_a"], enc["bt_b"]
    vp_iv = enc["vp_iv"]
    lam_iv = enc["lam_iv"]
    tgt_iv = enc["tgt_iv"]

    # Exact monotonicity of V_dip(B): d/dB gamma_exact'(V, B) = +s^2/(2 B^2 V^2) > 0
    # => V_dip'(B) < 0 => V_dip(B_b) <= V_dip(B) <= V_dip(B_a)
    vd_a = solve_V_dip_pt(B_a_mp)
    vd_b = solve_V_dip_pt(B_b_mp)
    vd_lo = iv.mpf(vd_b.a)
    vd_hi = iv.mpf(vd_a.b)
    if not (vp_iv.b < vd_lo.a):
        return None

    # Exact monotonicity of g_R(B) = gamma_exact(V_dip(B), B):
    #   dg_R/dB = -s^2 / (2 B^2 V_dip(B)) < 0
    #   => g_R(B_b) <= g_R(B) <= g_R(B_a)
    gR_b = g_exact_int_iv(vd_b, bt_b["B"])
    gR_a = g_exact_int_iv(vd_a, bt_a["B"])
    gR_iv = iv.mpf([gR_b.a, gR_a.b])
    if not (gR_iv.a > 0):
        return None

    # Verify E(2k, B) = -L_B(2k) <= -L_{B_a}(2k) < 0 (exact zero-wrapping since 2k < V_+(B_a))
    E_2k_ub = -(bt_a["lam"] * TWO_K + bt_a["tgt"])
    if not (E_2k_ub.b < 0):
        return None

    # Split [2k, vd_hi] at vd_left = vd_lo - delta so bb_2d_neg never hits the root at V_dip(B_b).
    # On [2k, vd_left]: gamma_exact'(V, B) < 0 strictly (2D B&B).
    # On [vd_left, vd_hi]: gamma_exact''(V, B) > 0 strictly (2D B&B).
    # Since gamma_exact'(V_dip(B), B) = 0 and V_dip(B) in [vd_lo, vd_hi], strict increase of
    # gamma_exact' on [vd_left, vd_hi] implies gamma_exact'(V, B) < 0 for ALL V in [vd_left, V_dip(B))!
    delta_dip = iv.mpf("1e-3")
    vd_left = max(iv.mpf(TWO_K.b) + iv.mpf("1e-3"), iv.mpf(vd_lo.a) - delta_dip)
    if not (vd_left.a > TWO_K.b and vd_left.b < vd_lo.a):
        vd_left = (TWO_K + vd_lo) / iv.mpf(2)

    # Exact monotonicity reduction to 1D at B_b:
    #   d/dB gamma_exact'(V, B) = +s^2/(2 B^2 V^2) > 0  => max over B in I_j is at B_b.
    #   d/dB gamma_exact''(V, B) = -s^2/(B^2 V^3) < 0   => min over B in I_j is at B_b.
    ok_dec, max_gp, dec_sp = bb_1d_neg(
        lambda V_c: g_exact_int_p_iv(V_c, bt_b["B"]),
        TWO_K.a, vd_left.b, max_splits=max_splits,
    )
    if not ok_dec:
        return None

    # Certify gamma_exact''(V, B) > 0 on ALL of I_j x [vd_left, vd_hi]
    ok_conv, max_neg_gpp, conv_sp = bb_1d_neg(
        lambda V_c: -g_exact_int_pp_iv(V_c, bt_b["B"]),
        vd_left.a, vd_hi.b, max_splits=max_splits,
    )
    if not ok_conv:
        return None

    # Region III: [V_dip(B), inf) covered uniformly by I_j x [vd_lo, inf)
    # Analytic tail cutoff V >= V_cut:
    qt_min = gR_iv - bmax_of(B_iv) / (iv.mpf(2) * vd_lo)
    if not (qt_min.a > 0):
        return None
    psi_ub = SIGMA**2 / (iv.mpf(4) * qt_min)
    # For V >= vd_lo > V_+(B_b), exact zero-wrapping lower bound: L_B(V) >= L_{B_b}(V)
    slope_inf = iv.mpf(2) * A_COEF * gR_iv.a + bt_b["lam"].a
    if not (slope_inf.a > 0):
        return None
    C_ub = psi_ub + gR_iv * BIG_SIGMA - bt_b["tgt"].a
    V_cut = max(iv.mpf(vd_lo.b) + iv.mpf("0.1"), iv.mpf((C_ub.b + iv.mpf(1)) / slope_inf.a))
    if not ((C_ub - slope_inf * V_cut).b < 0):
        return None

    # 2D outward-rounded B&B on I_j x [vd_lo, V_cut]
    def eval_tail(B_c, V_c):
        L_lb = bt_b["lam"] * V_c + bt_b["tgt"]
        return E_bmax_minus_L_iv(V_c, gR_iv, B_c, L_lb)

    ok_tail, max_e_III, tail_sp = bb_2d_neg(
        eval_tail, B_iv.a, B_iv.b, vd_lo.a, V_cut.b, max_splits=max_splits,
    )
    if not ok_tail:
        return None

    return dict(
        B_a=float(B_a_mp), B_b=float(B_b_mp),
        gR_min=float(gR_iv.a), gR_max=float(gR_iv.b),
        E_2k=float(E_2k_ub.b),
        max_gp=float(max_gp), dec_sp=dec_sp,
        min_gpp=float(-max_neg_gpp), conv_sp=conv_sp,
        max_e_III=float(max_e_III), tail_sp=tail_sp,
        V_cut=float(V_cut.b),
    )


# ---------------------------------------------------------------------------
# [P2] Linear-Bridge C^1 Concave Splice Verification on Subinterval [B_a, B_b]
# ---------------------------------------------------------------------------

STRIP_CELLS = 0


def strip_ratios(enc, eps, n_V=40, db=mp.mpf("0.0025")):
    """Upper bounds of excess / (L_B - H_int) on the two strips next to V_+(B), for all B of
    the leaf. The leaf is cut into B-cells of length <= db and each strip into n_V cells."""
    global STRIP_CELLS
    Ba, Bb = enc["B_a_mp"], enc["B_b_mp"]
    n_B = int(mp.ceil((Bb - Ba) / db - mp.mpf("1e-20")))
    n_B = max(n_B, 1)
    pts = [Ba + (Bb - Ba) * i / n_B for i in range(n_B)] + [Bb]
    worst = [mp.mpf(0), mp.mpf(0)]
    for i in range(n_B):
        sub = enclose_bitangent_interval(pts[i], pts[i + 1])
        B_c, vp = sub["B_iv"], sub["vp_iv"]
        glo, gvp = g_lo_of(B_c), g_exact_int_iv(vp, B_c)
        span = vp - TWO_K
        m = (gvp - glo) / span
        ranges = [
            ((iv.mpf(enc["bt_a"]["vp"].a) - eps).a, iv.mpf(vp.b).b),   # left strip of the leaf
            (iv.mpf(vp.a).a, (iv.mpf(enc["bt_b"]["vp"].b) + eps).b),   # right strip of the leaf
        ]
        for j, (v0, v1) in enumerate(ranges):
            v0, v1 = iv.mpf(v0), iv.mpf(v1)
            nodes = [(v0 + (v1 - v0) * iv.mpf(n) / iv.mpf(n_V)) for n in range(n_V + 1)]
            nodes[0], nodes[-1] = v0, v1
            cells = [iv.mpf([nodes[n].a, nodes[n + 1].b]) for n in range(n_V)]
            M, h = iv.mpf(0), None
            for V in cells:
                dp = (m if j == 0 else iv.mpf(0)) - g_exact_int_p_iv(V, B_c)
                M = iv.mpf(max(M.b, abs(dp).b))
                hh = (-iv.mpf("0.5") * H_int_pp_iv(V)).a
                h = hh if h is None else min(h, hh)
            h = iv.mpf(h)
            if not h.a > 0:
                return None
            for V in cells:
                d = iv.sqrt(TWO_K / V)
                g = glo + (gvp - glo) * ((V - TWO_K) / span) if j == 0 else gvp
                q = g - bmax_of(B_c) / (iv.mpf(2) * V)
                qi = q_int_iv(V)
                if not (q.a > 0 and qi.a > 0):
                    return None
                # the interior vertex is the admissible one: 2 B g sqrt(2k V) >= s^2
                if not (iv.mpf(2) * B_c * g * iv.sqrt(TWO_K * V)).a > (SIGMA**2).b:
                    return None
                r = SIGMA**2 * (iv.mpf(1) - d) ** 2 * M**2 / (iv.mpf(4) * qi**2 * q * h)
                if not r.b < 1:
                    return None
                worst[j] = max(worst[j], mp.mpf(r.b))
                STRIP_CELLS += 1
    return worst


def try_bridge_subinterval(B_a_mp, B_b_mp, eps_s="0.012", max_splits=6000):
    enc = enclose_bitangent_interval(B_a_mp, B_b_mp)
    if enc is None:
        return None
    B_iv = enc["B_iv"]
    bt_a, bt_b = enc["bt_a"], enc["bt_b"]
    vp_iv = enc["vp_iv"]
    g_lo_iv = g_lo_of(B_iv)
    g_vp_iv = g_exact_int_iv(vp_iv, B_iv)

    # Concavity of G_B (g_lin strictly decreasing) & lower boundedness (g_vp > 0)
    if not (g_vp_iv.a > 0 and g_vp_iv.b < g_lo_iv.a):
        return None

    # Verify E(2k, B) = -L_B(2k) <= -L_{B_a}(2k) < 0
    E_2k_ub = -(bt_a["lam"] * TWO_K + bt_a["tgt"])
    if not (E_2k_ub.b < 0):
        return None

    eps = iv.mpf(eps_s)
    span_iv = vp_iv - TWO_K
    m_lin_iv = (g_vp_iv - g_lo_iv) / span_iv

    # Ensure V_+(B_a) - eps > 2k
    V_L_end = iv.mpf(bt_a["vp"].a) - eps
    V_R_start = iv.mpf(bt_b["vp"].b) + eps
    if not (V_L_end.a > TWO_K.b):
        return None

    # 1)-2) Strips next to V_+(B). On the interior branch, with q = G_B' - bmax/(2V) and
    # q_i = q_int(V), the excess over H_int is A (q - q_i)^2 / q, and A = s^2 (1-d)^2 / (4 q_i^2):
    #     excess = s^2 (1-d)^2 (q - q_i)^2 / (4 q_i^2 q).
    # |q - q_i| <= M |V - V_+(B)| with M = sup |G_B'' - gamma'| over the strip, and
    # L_B - H_int >= h (V - V_+(B))^2 with h = inf(-H_int''/2) over the strip.
    ratios = strip_ratios(enc, eps)
    if ratios is None:
        return None
    ratio_L, ratio_R = ratios

    # 3) Left bridge bulk: I_j x [2k, V_+(B_a) - eps] (exact zero-wrapping L_B(V) >= L_{B_a}(V))
    # Exact algebraic cancellation of (V - 2k) eliminates the 0/0 singularity and
    # g_lo(B) wrapping near V = 2k:
    #   g_lin(V, B) - bmax(B)/(2V) = (V - 2k) * q_slope(V, B),
    #   q_slope(V, B) = (s^2 / (2B)) * (1/(2k*V) - 1/(2k*(V_+(B) - 2k))) + g_vp(B)/(V_+(B) - 2k).
    # For V >= 2k and g_lin(V, B) <= g_lo(B), Psi_{g_lin, bmax}(V) is either
    #   psi_c = s^2/(4*g_lin) - k*B  or  psi_i = s^2*(V - 2k) / (4*V^2*(1 + sqrt(2k/V))^2 * q_slope),
    # so hull(psi_c, psi_i) is a rigorous, singularity-free enclosure everywhere on [2k, V_L_end].
    def eval_bridge(B_c, V_c):
        q_slope = (
            (SIGMA**2 / (iv.mpf(2) * B_c))
            * (iv.mpf(1) / (TWO_K * V_c) - iv.mpf(1) / (TWO_K * span_iv))
            + g_vp_iv / span_iv
        )
        if not (q_slope.a > 0):
            return iv.mpf([0, 1])
        d_c = iv.sqrt(TWO_K / V_c)
        dv_c = V_c - TWO_K
        psi_i = (SIGMA**2 * dv_c) / (iv.mpf(4) * V_c**2 * (iv.mpf(1) + d_c) ** 2 * q_slope)
        g_lo_c = g_lo_of(B_c)
        g_c = g_lo_c + (g_vp_iv - g_lo_c) * (dv_c / span_iv)
        psi_c = SIGMA**2 / (iv.mpf(4) * g_c) - K_COEF * B_c
        psi_ub = _hull(psi_c, psi_i)
        A_c = BIG_SIGMA - iv.mpf(2) * A_COEF * V_c
        L_lb = bt_a["lam"] * V_c + bt_a["tgt"]
        return psi_ub + dv_c * q_slope * A_c - L_lb

    ok_L, max_e_L, sp_L = bb_2d_neg(
        eval_bridge, B_iv.a, B_iv.b, TWO_K.a, V_L_end.b, max_splits=max_splits,
    )
    if not ok_L:
        return None

    # 4) Right tail analytic cutoff V >= V_cut:
    qt_min_R = g_vp_iv - bmax_of(B_iv) / (iv.mpf(2) * V_R_start)
    if not (qt_min_R.a > 0):
        return None
    psi_ub_R = SIGMA**2 / (iv.mpf(4) * qt_min_R)
    slope_inf = iv.mpf(2) * A_COEF * g_vp_iv.a + bt_b["lam"].a
    if not (slope_inf.a > 0):
        return None
    C_ub = psi_ub_R + g_vp_iv * BIG_SIGMA - bt_b["tgt"].a
    V_cut = max(iv.mpf(V_R_start.b) + iv.mpf("0.1"), iv.mpf((C_ub.b + iv.mpf(1)) / slope_inf.a))
    if not ((C_ub - slope_inf * V_cut).b < 0):
        return None

    # 5) Right tail bulk: I_j x [V_+(B_b) + eps, V_cut] (exact zero-wrapping L_B(V) >= L_{B_b}(V))
    def eval_tail_R(B_c, V_c):
        L_lb = bt_b["lam"] * V_c + bt_b["tgt"]
        return E_bmax_minus_L_iv(V_c, g_vp_iv, B_c, L_lb)

    ok_R, max_e_R, sp_R = bb_2d_neg(
        eval_tail_R, B_iv.a, B_iv.b, V_R_start.a, V_cut.b, max_splits=max_splits,
    )
    if not ok_R:
        return None

    return dict(
        B_a=float(B_a_mp), B_b=float(B_b_mp),
        g_gap_min=float((g_lo_iv - g_vp_iv).a),
        E_2k=float(E_2k_ub.b),
        ratio_L=float(ratio_L),
        ratio_R=float(ratio_R),
        max_e_L=float(max_e_L), sp_L=sp_L,
        max_e_R=float(max_e_R), sp_R=sp_R,
        V_cut=float(V_cut.b),
    )


def adaptive_cover(B_lo_s, B_hi_s, try_fn, init_breaks, max_depth=14):
    """Covers [B_lo_s, B_hi_s] exactly with contiguous subintervals [B_a, B_b].
    Refines by midpoint bisection wherever try_fn returns None."""
    pts = [mp.mpf(s) for s in init_breaks]
    stack = [(pts[i], pts[i + 1], 0) for i in range(len(pts) - 1)][::-1]
    leaves = []
    while stack:
        a, b, depth = stack.pop()
        res = try_fn(a, b)
        if res is not None:
            leaves.append(res)
            continue
        check(depth < max_depth, f"Unresolved B-interval [{mp.nstr(a, 12)}, {mp.nstr(b, 12)}] at depth {depth}")
        mid = (a + b) / 2
        stack.append((mid, b, depth + 1))
        stack.append((a, mid, depth + 1))
    # Verify exact gap-free contiguous tiling of [B_lo_s, B_hi_s]
    check(len(leaves) > 0, "Empty partition")
    check(leaves[0]["B_a"] == float(mp.mpf(B_lo_s)), "Partition start mismatch")
    check(leaves[-1]["B_b"] == float(mp.mpf(B_hi_s)), "Partition end mismatch")
    for i in range(len(leaves) - 1):
        check(leaves[i]["B_b"] == leaves[i + 1]["B_a"], f"Gap between leaf {i} and {i+1}")
    return leaves


def main():
    t0 = time.time()
    print("=" * 94)
    print("B14 2D CONTINUUM PROOF ACROSS ALL B in [4.7434165, 9.00] (mpmath.iv)")
    print("Precision: iv.dps = 50, mp.dps = 60 | Outward-rounded 2D branch-and-bound")
    print("=" * 94)

    # -----------------------------------------------------------------------
    # [P0] Constants & B-independent global concavity of H_int on [2k, 0.50]
    # -----------------------------------------------------------------------
    B_cap = iv.sqrt(iv.mpf("22.5"))
    B_min = iv.mpf("4.7434165")
    B_mid = iv.mpf("8.50")
    B_max = iv.mpf("9.00")
    check(B_min.a > B_cap.b, "B_min not strictly above B_cap")
    # Analytic verification that tau_B(B) < V_-(B) < 2k < V_+(B) for ALL B > B_cap:
    c_tau = iv.mpf(4) * A_COEF**2 - A_COEF * BIG_SIGMA / K_COEF
    check(c_tau.b < 0, f"Expected 4a^2 - aS/k < 0, got {c_tau}")
    check(iv.mpf(0) in (H_low_p_iv(TWO_K, B_cap) - H_int_p_iv(TWO_K)), "B_cap slope match failed")
    check(iv.mpf(0) in (tau_B_of(B_cap) - TWO_K), "tau_B(B_cap) != 2k")
    ok_h, max_hpp, h_sp = bb_1d_neg(H_int_pp_iv, TWO_K.a, iv.mpf("0.50").b, max_splits=4000)
    check(ok_h, "H_int'' < 0 failed on [0.20, 0.50]")
    print(f"\n[P0] GLOBAL SETUP & B-INDEPENDENT CONCAVITY")
    print(f"  B_cap = sqrt(22.5) = {mp.nstr(mp.sqrt(mp.mpf('22.5')), 18)} < B_min = 4.7434165")
    print(f"  Analytic branch validity: 4a^2 - aS/k = {float(c_tau.a):.2f} < 0 => d/dB H_low'(tau_B(B), B) > 0")
    print(f"    => tau_B(B) < V_-(B) < 2k < V_+(B) for ALL B > B_cap simultaneously")
    print(f"  H_int''(V) <= {float(max_hpp):.6f} < 0 on ALL V in [0.20, 0.50] ({h_sp} splits, 0 unresolved)")
    print(f"  H_low''(V, B) = -4k*g_lo(B)*Sigma / V^3 < 0 analytically for ALL V > 0, B > 0")

    # -----------------------------------------------------------------------
    # [P1] Direct C^1 concave splice across ALL of B in [4.7434165, 8.50]
    # -----------------------------------------------------------------------
    print(f"\n[P1] DIRECT C^1 CONCAVE SPLICE: ALL B in [4.7434165, 8.50] x V in (0, inf)")
    init_p1 = [
        "4.7434165", "4.80", "5.00", "5.25", "5.50", "6.00", "6.50",
        "7.00", "7.50", "8.00", "8.25", "8.40", "8.50",
    ]
    leaves_p1 = adaptive_cover("4.7434165", "8.50", try_direct_subinterval, init_p1)
    # Verify max V_dip across [4.7434165, 8.50] is strictly inside [0.20, 0.50]
    vd_max = solve_V_dip_pt(mp.mpf("4.7434165"))
    check(vd_max.b < iv.mpf("0.50").a, f"V_dip(B_min) exceeds 0.50: {vd_max}")
    tot_dec_sp = sum(r["dec_sp"] for r in leaves_p1)
    tot_conv_sp = sum(r["conv_sp"] for r in leaves_p1)
    tot_tail_sp = sum(r["tail_sp"] for r in leaves_p1)
    worst_gp = max(r["max_gp"] for r in leaves_p1)
    worst_gpp = min(r["min_gpp"] for r in leaves_p1)
    worst_e2k_p1 = max(r["E_2k"] for r in leaves_p1)
    worst_eIII_p1 = max(r["max_e_III"] for r in leaves_p1)
    min_gR_p1 = min(r["gR_min"] for r in leaves_p1)
    print(f"  SUBINTERVALS: {len(leaves_p1)} contiguous leaves covering [4.7434165, 8.50] (0 gaps, 0 unresolved)")
    print(f"  V_dip(4.7434165) <= {float(vd_max.b):.6f} < 0.50 (inside certified H_int'' < 0 domain)")
    print(f"  g_R(B) >= {min_gR_p1:.6f} > 0 | max gamma_exact' <= {worst_gp:+.2e} ({tot_dec_sp} 1D splits)")
    print(f"  min gamma_exact'' >= {worst_gpp:+.2e} ({tot_conv_sp} 1D splits) | max E(2k) <= {worst_e2k_p1:+.2e}")
    print(f"  max E_III <= {worst_eIII_p1:+.2e} ({tot_tail_sp} 2D splits)")
    print(f"  Summary of first/last and coarsest leaves:")
    sample_idx = sorted(set([0, 1, 2, len(leaves_p1) // 2, len(leaves_p1) - 2, len(leaves_p1) - 1]))
    for i in sample_idx:
        r = leaves_p1[i]
        print(f"    [{r['B_a']:.7f}, {r['B_b']:.7f}] gR>={r['gR_min']:.5f} "
              f"g'<={r['max_gp']:+.2e}({r['dec_sp']}) g''>={r['min_gpp']:+.2e}({r['conv_sp']}) "
              f"E_III<={r['max_e_III']:+.2e}({r['tail_sp']}) V_cut={r['V_cut']:.2f}")

    # -----------------------------------------------------------------------
    # [P2] Linear-bridge C^1 concave splice across ALL of B in [8.50, 9.00]
    # -----------------------------------------------------------------------
    print(f"\n[P2] LINEAR-BRIDGE C^1 CONCAVE SPLICE: ALL B in [8.50, 9.00] x V in (0, inf)")
    init_p2 = [
        "8.50", "8.55", "8.60", "8.65", "8.70", "8.75", "8.80", "8.85",
        "8.90", "8.92", "8.94", "8.96", "8.97", "8.98", "8.985", "8.99",
        "8.995", "9.00",
    ]
    leaves_p2 = adaptive_cover("8.50", "9.00", try_bridge_subinterval, init_p2)
    tot_spL = sum(r["sp_L"] for r in leaves_p2)
    tot_spR = sum(r["sp_R"] for r in leaves_p2)
    min_gap_p2 = min(r["g_gap_min"] for r in leaves_p2)
    max_ratL = max(r["ratio_L"] for r in leaves_p2)
    max_ratR = max(r["ratio_R"] for r in leaves_p2)
    worst_eL = max(r["max_e_L"] for r in leaves_p2)
    worst_eR = max(r["max_e_R"] for r in leaves_p2)
    worst_e2k_p2 = max(r["E_2k"] for r in leaves_p2)
    print(f"  SUBINTERVALS: {len(leaves_p2)} contiguous leaves covering [8.50, 9.00] (0 gaps, 0 unresolved)")
    print(f"  min(g_lo - g_vp) >= {min_gap_p2:+.6f} > 0 | max E(2k) <= {worst_e2k_p2:+.2e}")
    print(f"  strips: {STRIP_CELLS} cells")
    print(f"  curv_L ratio <= {max_ratL:.5f} < 1 | curv_R ratio <= {max_ratR:.5f} < 1")
    print(f"  max E_bridge_L <= {worst_eL:+.2e} ({tot_spL} 2D splits) | max E_tail_R <= {worst_eR:+.2e} ({tot_spR} 2D splits)")
    sample_idx2 = sorted(set([0, len(leaves_p2) // 3, (2 * len(leaves_p2)) // 3, len(leaves_p2) - 2, len(leaves_p2) - 1]))
    for i in sample_idx2:
        r = leaves_p2[i]
        print(f"    [{r['B_a']:.5f}, {r['B_b']:.5f}] gap>={r['g_gap_min']:+.6f} "
              f"rL={r['ratio_L']:.4f} rR={r['ratio_R']:.4f} "
              f"EL<={r['max_e_L']:+.2e}({r['sp_L']}) ER<={r['max_e_R']:+.2e}({r['sp_R']})")

    # -----------------------------------------------------------------------
    # [P3] Continuity check between P1 and P2 at B = 8.50
    # -----------------------------------------------------------------------
    check(leaves_p1[-1]["B_b"] == leaves_p2[0]["B_a"] == 8.5, "P1/P2 seam mismatch at B=8.50")

    elapsed = time.time() - t0
    tot_2d_splits = tot_tail_sp + tot_spL + tot_spR
    tot_1d_splits = h_sp + tot_dec_sp + tot_conv_sp
    print("\n" + "=" * 94)
    print(f"ALL B14 CONTINUUM VERIFICATIONS PASSED (EXIT 0) in {elapsed:.2f}s")
    print(f"  Domain certified: ALL B in [4.7434165, 9.00] x ALL V in (0, inf)")
    print(f"  Leaves: {len(leaves_p1)} (P1 direct) + {len(leaves_p2)} (P2 bridge) = {len(leaves_p1) + len(leaves_p2)}")
    print(f"  Total 2D B&B splits: {tot_2d_splits} | 1D splits: {tot_1d_splits} | Unresolved cells: 0")
    print(f"  Assertions passed: {ASSERTION_COUNT}")
    print("=" * 94)


if __name__ == "__main__":
    main()
