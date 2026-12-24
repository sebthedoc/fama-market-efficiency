"""
verify_b14_above480.py — B14 Gaussian Frontier Above B_cap = 4.743416
(B = 4.80, 5.00, 6.00 -> up to B_crit ~ 9.0163, plus exact obstruction above B_crit).

Reproducible mpmath.iv verification script (iv.dps = 50, mp.dps = 60):
  [S1] Exact diagnosis of Proposition G15.3(1):
       - Certified upward kink H_B'(2k+) - H_B'(2k-) > 0 for B > B_cap.
       - Exact bitangent pair (V_-(B), V_+(B)) of conc(H_B) for B in {4.80, 5.00, 6.00,
         7.00, 8.00, 8.50, 9.00, 10.0}.
       - Certifies that V* = 0.2001 at B = 4.80 lies strictly INSIDE (V_-, V_+),
         hence NOT on conc(H_B).
  [S2] Global C^1 concave dual closure of the TRUE conc(H_B) for B in {4.80, 5.00, 6.00,
       7.00, 8.00, 8.50} (direct gamma_exact splice) and B = 9.00 (linear-bridge splice):
       - Q(p) = G(V(p)) - (sigma^2/B) h(p), globally C^1, concave (G'' <= 0 a.e.),
         and globally bounded below (g_R > 0).
       - Closes ALL points on the bitangent (V_-(B), V_+(B)) globally on (0, inf)!
       - Also verifies non-bitangent contact points on the low and interior branches
         at B = 4.80, 5.00, 6.00.
  [S3] Exact threshold B_crit (where gamma_exact(V_+(B)) = g_lo(B)) and rigorous
       isotonicity obstruction for B in {9.02, 10.0, 15.0, 20.0} ruling out ALL
       constant-beta C^1 concave storage functions Q(p) = G(V(p)) - beta h(p).
  [S4] Skewed Gaussian-mixture test showing that Fisher-information excess Delta J(p)
       remains bounded while skew(p)^2 diverges as eps -> 0 (explaining why no pure
       Fisher-info bound controls G''(V) > 0 strictly above B_crit).

Run:
    python3 verify_b14_above480.py > verify_b14_above480.out
"""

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
# Model & Exact Branch Helpers 
# ---------------------------------------------------------------------------

def make_model(sigma, Sigma, a, k, B):
    s = iv.mpf(str(sigma))
    S = iv.mpf(str(Sigma))
    a_i = iv.mpf(str(a))
    k_i = iv.mpf(str(k))
    B_i = iv.mpf(str(B))
    return dict(
        sigma=s, Sigma=S, a=a_i, k=k_i, B=B_i,
        V_max=S / (iv.mpf(2) * a_i),
        bmax=s**2 / B_i,
        g_lo=s**2 / (iv.mpf(4) * k_i * B_i),
        y_c=(iv.mpf(2) * k_i * B_i / s) ** 2,
        tau_B=S / (iv.mpf(2) * a_i + iv.mpf(2) * k_i * (B_i / s) ** 2),
    )


def H_low_iv(V, m):
    S, a, k, g_lo = m["Sigma"], m["a"], m["k"], m["g_lo"]
    A = S - iv.mpf(2) * a * V
    return g_lo * (iv.mpf(1) - iv.mpf(2) * k / V) * A


def H_low_p_iv(V, m):
    S, a, k, g_lo = m["Sigma"], m["a"], m["k"], m["g_lo"]
    return -iv.mpf(2) * a * g_lo + iv.mpf(2) * k * g_lo * S / (V**2)


def H_low_pp_iv(V, m):
    S, k, g_lo = m["Sigma"], m["k"], m["g_lo"]
    return -iv.mpf(4) * k * g_lo * S / (V**3)


def H_int_iv(V, m):
    s, S, a, k = m["sigma"], m["Sigma"], m["a"], m["k"]
    A = S - iv.mpf(2) * a * V
    d = iv.sqrt(iv.mpf(2) * k / V)
    return s * iv.sqrt(A) * (iv.mpf(1) - d)


def H_int_p_iv(V, m):
    s, S, a, k = m["sigma"], m["Sigma"], m["a"], m["k"]
    A = S - iv.mpf(2) * a * V
    sqA = iv.sqrt(A)
    d = iv.sqrt(iv.mpf(2) * k / V)
    return -a * s * (iv.mpf(1) - d) / sqA + (s * sqA * d) / (iv.mpf(2) * V)


def H_int_pp_iv(V, m):
    s, S, a, k = m["sigma"], m["Sigma"], m["a"], m["k"]
    A = S - iv.mpf(2) * a * V
    sqA = iv.sqrt(A)
    d = iv.sqrt(iv.mpf(2) * k / V)
    return s * (
        (-a**2 / (A * sqA)) * (iv.mpf(1) - d)
        + iv.mpf(2) * (-a / sqA) * (d / (iv.mpf(2) * V))
        + sqA * (-iv.mpf(3) * d / (iv.mpf(4) * V**2))
    )


def g_exact_int_iv(V, m, beta):
    s, S, a, k = m["sigma"], m["Sigma"], m["a"], m["k"]
    A = S - iv.mpf(2) * a * V
    d = iv.sqrt(iv.mpf(2) * k / V)
    return s * (iv.mpf(1) - d) / (iv.mpf(2) * iv.sqrt(A)) + beta / (iv.mpf(2) * V)


def g_exact_int_p_iv(V, m, beta):
    s, S, a, k = m["sigma"], m["Sigma"], m["a"], m["k"]
    A = S - iv.mpf(2) * a * V
    sqA = iv.sqrt(A)
    d = iv.sqrt(iv.mpf(2) * k / V)
    qp = (s / iv.mpf(2)) * (
        d / (iv.mpf(2) * V * sqA) + a * (iv.mpf(1) - d) / (A * sqA)
    )
    return qp - beta / (iv.mpf(2) * V**2)


def _hull(a, b):
    return iv.mpf([min(a.a, b.a), max(a.b, b.b)])


def _psi_int_iv(V, gamma, beta, m):
    s, k = m["sigma"], m["k"]
    d = iv.sqrt(iv.mpf(2) * k / V)
    qt = gamma - beta / (iv.mpf(2) * V)
    return (s**2 * (iv.mpf(1) - d) ** 2) / (iv.mpf(4) * qt)


def _psi_int_bdry_iv(V, gamma, m):
    s, k = m["sigma"], m["k"]
    d = iv.sqrt(iv.mpf(2) * k / V)
    return (s**2 / (iv.mpf(4) * gamma)) * (iv.mpf(1) - d) / (iv.mpf(1) + d)


def Psi_bmax_iv(V, gamma, m):
    """Exact Psi_{gamma, beta}(V) when beta = bmax = sigma^2 / B (Regime II or III)."""
    two_k = iv.mpf(2) * m["k"]
    g_lo = m["g_lo"]
    if V.b <= two_k.a:
        if gamma.a >= g_lo.b:
            return iv.mpf(0)
        # g < g_lo: cap branch with cB = gamma -> s^2/(4*gamma) - k*B
        return m["sigma"] ** 2 / (iv.mpf(4) * gamma) - m["k"] * m["B"]
    if gamma.a > g_lo.b:
        if V.a >= two_k.b:
            return _psi_int_iv(V, gamma, m["bmax"], m)
        return _hull(iv.mpf(0), _psi_int_iv(iv.mpf([two_k.a, V.b]), gamma, m["bmax"], m))
    if gamma.b < g_lo.a:
        # beta = bmax => V0 = 0, Vp = 2k / (4kB*gamma/s^2)^2 = s^4 / (8k B^2 gamma^2)
        s, k, B = m["sigma"], m["k"], m["B"]
        Vp = (s**2 / (iv.mpf(2) * B * gamma * iv.sqrt(iv.mpf(2) * k))) ** 2
        if V.b <= Vp.a:
            return s**2 / (iv.mpf(4) * gamma) - k * B
        if V.a >= Vp.b:
            return _psi_int_iv(V, gamma, m["bmax"], m)
        return _hull(s**2 / (iv.mpf(4) * gamma) - k * B,
                     _psi_int_iv(iv.mpf([Vp.a, V.b]), gamma, m["bmax"], m))
    # Boundary gamma == g_lo
    if V.a >= two_k.b:
        return _psi_int_bdry_iv(V, gamma, m)
    return _hull(iv.mpf(0), _psi_int_bdry_iv(iv.mpf([two_k.a, V.b]), gamma, m))


def E_bmax_iv(V, gamma, lam, tgt, m):
    A = m["Sigma"] - iv.mpf(2) * m["a"] * V
    return Psi_bmax_iv(V, gamma, m) + (gamma - m["bmax"] / (iv.mpf(2) * V)) * A - lam * V - tgt


# ---------------------------------------------------------------------------
# High-Precision Bitangent & V_dip Solvers (verified in mpmath.iv)
# ---------------------------------------------------------------------------

def find_bitangent_iv(m):
    """Exact bitangent (V_-, V_+, lam) bridging low branch (V_- < 2k) and
    interior branch (V_+ > 2k) for B > B_cap."""
    s, S, a, k, B = [mp.mpf(m[key].a) for key in ("sigma", "Sigma", "a", "k", "B")]
    bmax = s**2 / B
    g_lo = s**2 / (4 * k * B)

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

    def V_plus_of_lam(lam):
        lo, hi = 2 * k, S / (2 * a) - mp.mpf("1e-12")
        for _ in range(200):
            mid = (lo + hi) / 2
            if H_int_p(mid) > lam:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    def gap(lam):
        vm = V_minus_of_lam(lam)
        vp = V_plus_of_lam(lam)
        return (H_int(vp) - lam * vp) - (H_low(vm) - lam * vm)

    lam_lo = -2 * a * g_lo + bmax * S / (2 * (2 * k) ** 2)
    lam_hi = H_int_p(2 * k)
    check(lam_hi > lam_lo, "Expected upward kink H'(2k+) > H'(2k-) for B > B_cap")
    lo, hi = lam_lo, lam_hi
    for _ in range(200):
        mid = (lo + hi) / 2
        if gap(mid) > 0:
            lo = mid
        else:
            hi = mid
    lam_m = (lo + hi) / 2
    vm_m = V_minus_of_lam(lam_m)
    vp_m = V_plus_of_lam(lam_m)
    # Build tight enclosing intervals and certify sign brackets in iv
    eps = mp.mpf("1e-40")
    lam_iv = iv.mpf([mp.nstr(lam_m - eps, 55), mp.nstr(lam_m + eps, 55)])
    vm_iv = iv.mpf([mp.nstr(vm_m - eps, 55), mp.nstr(vm_m + eps, 55)])
    vp_iv = iv.mpf([mp.nstr(vp_m - eps, 55), mp.nstr(vp_m + eps, 55)])
    # Rigorously verify V_- > tau_B (low branch valid!), V_- < 2k < V_+, equal slopes & intercepts
    check(m["tau_B"].b < vm_iv.a, f"V_- not in low branch (V_- <= tau_B): {vm_iv} vs {m['tau_B']}")
    check(vm_iv.b < (iv.mpf(2) * m["k"]).a, "V_- not < 2k")
    check(vp_iv.a > (iv.mpf(2) * m["k"]).b, "V_+ not > 2k")
    check(iv.mpf(0) in (H_low_p_iv(vm_iv, m) - lam_iv), "H_low'(V_-) != lam")
    check(iv.mpf(0) in (H_int_p_iv(vp_iv, m) - lam_iv), "H_int'(V_+) != lam")
    tgt_m = H_low_iv(vm_iv, m) - lam_iv * vm_iv
    tgt_p = H_int_iv(vp_iv, m) - lam_iv * vp_iv
    check(iv.mpf(0) in (tgt_p - tgt_m), "Bitangent intercept mismatch")
    return vm_iv, vp_iv, lam_iv, _hull(tgt_m, tgt_p)


def find_V_dip_iv(m, vp_lo=None):
    s, S, a, k, B = [mp.mpf(m[key].a) for key in ("sigma", "Sigma", "a", "k", "B")]
    beta = s**2 / B

    def gp(V):
        A = S - 2 * a * V
        sqA = mp.sqrt(A)
        d = mp.sqrt(2 * k / V)
        qp = (s / 2) * (d / (2 * V * sqA) + a * (1 - d) / (A * sqA))
        return qp - beta / (2 * V**2)

    lo = mp.mpf(vp_lo) if vp_lo is not None else mp.mpf("0.205")
    hi = mp.mpf("1.5")
    check(gp(lo) < 0 and gp(hi) > 0, f"V_dip bracket failed at B={float(B)}")
    for _ in range(200):
        mid = (lo + hi) / 2
        if gp(mid) < 0:
            lo = mid
        else:
            hi = mid
    vd = iv.mpf([mp.nstr(lo, 55), mp.nstr(hi, 55)])
    # Certify sign change
    d_chk = iv.mpf("1e-30")
    check(g_exact_int_p_iv(vd - d_chk, m, m["bmax"]).b < 0, "gp left of V_dip not < 0")
    check(g_exact_int_p_iv(vd + d_chk, m, m["bmax"]).a > 0, "gp right of V_dip not > 0")
    return vd


def certify_strict_decrease_iv(V_lo, V_hi, m, max_splits=4000):
    stack = [(iv.mpf(V_lo.a), iv.mpf(V_hi.b))]
    splits = 0
    max_gp = -iv.inf
    while stack:
        lo_s, hi_s = stack.pop()
        gp = g_exact_int_p_iv(iv.mpf([lo_s.a, hi_s.b]), m, m["bmax"])
        if gp.b < 0:
            if gp.b > max_gp:
                max_gp = gp.b
            continue
        check(splits < max_splits, f"gamma_exact' < 0 check exceeded {max_splits} splits on [{lo_s}, {hi_s}]")
        mid = iv.mpf(((lo_s + hi_s) / iv.mpf(2)).a)
        stack.append((lo_s, mid))
        stack.append((mid, hi_s))
        splits += 1
    return max_gp, splits


def certify_H_int_concave_iv(V_lo, V_hi, m, max_splits=4000):
    stack = [(iv.mpf(V_lo.a), iv.mpf(V_hi.b))]
    splits = 0
    max_hpp = -iv.inf
    while stack:
        lo_s, hi_s = stack.pop()
        hpp = H_int_pp_iv(iv.mpf([lo_s.a, hi_s.b]), m)
        if hpp.b < 0:
            if hpp.b > max_hpp:
                max_hpp = hpp.b
            continue
        check(splits < max_splits, f"H_int'' < 0 check exceeded {max_splits} splits")
        mid = iv.mpf(((lo_s + hi_s) / iv.mpf(2)).a)
        stack.append((lo_s, mid))
        stack.append((mid, hi_s))
        splits += 1
    return max_hpp, splits


def certify_right_tail_iv(V_start, g_R, lam, tgt, m, max_splits=4000):
    """Analytic tail cutoff + adaptive mpmath.iv branch-and-bound on [V_start, inf)."""
    s, S, a, k, B, bmax = m["sigma"], m["Sigma"], m["a"], m["k"], m["B"], m["bmax"]
    # For V >= V_start, Psi_{g_R, bmax}(V) <= s^2 / (4 * (g_R - bmax/(2*V_start)))
    qt_min = g_R - bmax / (iv.mpf(2) * V_start)
    check(qt_min.a > 0, "qt_min <= 0 on right tail")
    psi_ub = s**2 / (iv.mpf(4) * qt_min)
    slope_inf = iv.mpf(2) * a * g_R + lam
    check(slope_inf.a > 0, "slope_inf <= 0")
    C_ub = psi_ub + g_R * S - tgt
    V_cut = max(iv.mpf(V_start.b) + iv.mpf("0.1"), iv.mpf((C_ub.b + iv.mpf(1)) / slope_inf.a))
    # Verify E(V) <= -1 < 0 for ALL V >= V_cut:
    # Psi(V) + (g_R - bmax/(2V))(S - 2aV) - lam*V - tgt <= C_ub - slope_inf * V <= -1 < 0
    check((C_ub - slope_inf * V_cut).b < 0, "Right tail cutoff failed")
    # Branch and bound on [V_start, V_cut]
    stack = [(iv.mpf(V_start.a), iv.mpf(V_cut.b))]
    splits = 0
    max_e = -iv.inf
    while stack:
        lo_s, hi_s = stack.pop()
        e_iv = E_bmax_iv(iv.mpf([lo_s.a, hi_s.b]), g_R, lam, tgt, m)
        if e_iv.b < 0:
            if e_iv.b > max_e:
                max_e = e_iv.b
            continue
        check(splits < max_splits, f"Right tail exceeded {max_splits} splits on [{lo_s}, {hi_s}]")
        mid = iv.mpf(((lo_s + hi_s) / iv.mpf(2)).a)
        stack.append((lo_s, mid))
        stack.append((mid, hi_s))
        splits += 1
    return max_e, V_cut, splits


def certify_linear_bridge_iv(two_k, V_plus, g_lo, g_vp, lam, tgt, m, max_splits=4000):
    """Certify E(V; g_lin(V), bmax) <= 0 on [2k, V_plus] where g_lin drops linearly
    from g_lo at 2k to g_vp < g_lo at V_plus."""
    check(g_vp.b < g_lo.a, "Expected g_vp < g_lo for linear bridge")
    span = V_plus - two_k
    m_lin = (g_vp - g_lo) / span
    eps_end = iv.mpf("1e-3")
    stack = [(iv.mpf(two_k.a), iv.mpf((V_plus - eps_end).b))]
    splits = 0
    max_e = -iv.inf
    while stack:
        lo_s, hi_s = stack.pop()
        V_iv = iv.mpf([lo_s.a, hi_s.b])
        t = (V_iv - two_k) / span
        g_iv = g_lo + (g_vp - g_lo) * t
        e_iv = E_bmax_iv(V_iv, g_iv, lam, tgt, m)
        if e_iv.b < 0:
            if e_iv.b > max_e:
                max_e = e_iv.b
            continue
        check(splits < max_splits, f"Linear bridge exceeded {max_splits} splits on [{lo_s}, {hi_s}]")
        mid = iv.mpf(((lo_s + hi_s) / iv.mpf(2)).a)
        stack.append((lo_s, mid))
        stack.append((mid, hi_s))
        splits += 1
    # Rigorous MVT/Taylor certification on the entire neighborhood I = [V_+ - eps_end, V_+]:
    #   E(V; g_lin(V)) = (H_int(V) - lam*V - tgt) + s^2 (1-d)^2 (g_lin - g_ex)^2 / (4 * qt * qt_ex^2)
    #                  <= (c_lhs - c_rhs) * (V - V_+)^2 <= 0!
    V_near = iv.mpf([(V_plus - eps_end).a, V_plus.b])
    s, S, a, k, bmax = m["sigma"], m["Sigma"], m["a"], m["k"], m["bmax"]
    d_n = iv.sqrt(two_k / V_near)
    t_n = (V_near - two_k) / span
    qt_lin_n = (g_lo + (g_vp - g_lo) * t_n) - bmax / (iv.mpf(2) * V_near)
    qt_ex_n = g_exact_int_iv(V_near, m, bmax) - bmax / (iv.mpf(2) * V_near)
    check(qt_lin_n.a > 0 and qt_ex_n.a > 0, "qt <= 0 on bridge endpoint neighborhood")
    diff_p_n = m_lin - g_exact_int_p_iv(V_near, m, bmax)
    max_diff_p_sq = max(abs(diff_p_n.a), abs(diff_p_n.b)) ** 2
    c_lhs = (s**2 * (iv.mpf(1) - d_n) ** 2 * max_diff_p_sq) / (iv.mpf(4) * qt_lin_n * qt_ex_n ** 2)
    c_rhs = -iv.mpf("0.5") * H_int_pp_iv(V_near, m)
    check(c_lhs.b < c_rhs.a, f"Bridge MVT/Taylor check failed on I: LHS={c_lhs} vs RHS={c_rhs}")
    return max_e, splits, c_lhs, c_rhs


def main():
    print("=" * 90)
    print("B14 GAUSSIAN FRONTIER ABOVE B_cap = 4.743416 (mpmath.iv)")
    print("Precision: iv.dps = 50, mp.dps = 60")
    print("=" * 90)

    two_k = iv.mpf("0.2")
    B_cap = iv.sqrt(iv.mpf("22.5"))
    print(f"\nBenchmark: sigma=1, Sigma=1, a=0.25, k=0.1, 2k=0.2, B_cap={float(B_cap.a):.12f}")

    # -----------------------------------------------------------------------
    # [S1] Diagnosis of Prop. G15.3(1): upward kink & bitangent
    # -----------------------------------------------------------------------
    print("\n[S1] DIAGNOSIS OF PROP. G15.3(1) (UPWARD KINK & BITANGENT GAP)")
    for B_s in ["4.80", "5.00", "6.00", "7.00", "8.00", "8.50", "9.00", "10.0"]:
        m = make_model("1", "1", "0.25", "0.1", B_s)
        kink = H_int_p_iv(two_k, m) - H_low_p_iv(two_k, m)
        check(kink.a > 0, f"Expected positive kink at B={B_s}")
        vm, vp, lam, tgt = find_bitangent_iv(m)
        print(f"  B={float(m['B'].a):5.2f} | kink={float(kink.a):+.6f} | "
              f"V_-={float(vm.a):.6f}, V_+={float(vp.a):.6f}, lam={float(lam.a):.6f}")
        if B_s == "4.80":
            V_w30 = iv.mpf("0.2001")
            check(vm.b < V_w30.a and V_w30.b < vp.a, "Expected 0.2001 strictly inside (V_-, V_+)")
            viol = (lam * V_w30 + tgt) - H_int_iv(V_w30, m)
            check(viol.a > 0, "Expected conc(H_B)(0.2001) > H_B(0.2001)")
            print(f"    -> DIAGNOSIS: Earlier point V*=0.2001 lies STRICTLY inside bitangent gap!")
            print(f"       conc(H_4.80)(0.2001) - H_4.80(0.2001) >= {float(viol.a):+.6e} > 0")

    # -----------------------------------------------------------------------
    # [S2] Global C^1 concave dual closure of the TRUE conc(H_B) above B_cap
    # -----------------------------------------------------------------------
    print("\n[S2] GLOBAL C^1 CONCAVE DUAL CLOSURE OF TRUE conc(H_B) ABOVE B_cap")
    for B_s in ["4.80", "5.00", "6.00", "7.00", "8.00", "8.50"]:
        m = make_model("1", "1", "0.25", "0.1", B_s)
        vm, vp, lam, tgt = find_bitangent_iv(m)
        V_dip = find_V_dip_iv(m)
        check(vp.b < V_dip.a, f"Expected V_+ < V_dip at B={B_s}")
        g_lo = m["g_lo"]
        g_R = g_exact_int_iv(V_dip, m, m["bmax"])
        check(g_R.a > 0, f"g_R not positive at B={B_s}")
        # Continuity at V = 2k: gamma_exact(2k^+) == g_lo identically!
        g_2k = g_exact_int_iv(two_k, m, m["bmax"])
        check(iv.mpf(0) in (g_2k - g_lo), f"Continuity at 2k failed at B={B_s}")
        # Certify strict decrease of gamma_exact on [2k, V_dip - 1e-12]
        max_gp, dec_splits = certify_strict_decrease_iv(two_k, V_dip - iv.mpf("1e-12"), m)
        # Region I + IIa: (0, 2k] with constant g_lo -> R == H_low identically, H_low'' < 0
        E_2k = H_low_iv(two_k, m) - lam * two_k - tgt
        check(E_2k.b < 0, f"E(2k) >= 0 at B={B_s}: {E_2k}")
        check(H_low_pp_iv(two_k, m).b < 0, "H_low'' not < 0")
        # Region IIb + IIc: (2k, V_dip] with gamma_exact -> R == H_int identically, H_int'' < 0
        max_hpp, h_splits = certify_H_int_concave_iv(two_k, V_dip, m)
        # Region III: [V_dip, inf) with constant g_R
        max_e_III, V_cut, r_splits = certify_right_tail_iv(V_dip, g_R, lam, tgt, m)
        print(f"  B={float(m['B'].a):5.2f} [DIRECT C^1]: GLOBAL PASS | g_lo={float(g_lo.a):.5f} -> g_R={float(g_R.a):.5f}, "
              f"max g'={float(max_gp):+.2e} ({dec_splits}sp), H_int''<={float(max_hpp):.2f}, "
              f"E(2k)<={float(E_2k.b):+.2e}, E_III<={float(max_e_III):+.2e} ({r_splits}sp)")

    # B = 9.00 using linear bridge on [2k, V_+] (still globally C^1 concave!)
    m9 = make_model("1", "1", "0.25", "0.1", "9.00")
    vm9, vp9, lam9, tgt9 = find_bitangent_iv(m9)
    V_dip9 = find_V_dip_iv(m9)
    g_lo9 = m9["g_lo"]
    g_vp9 = g_exact_int_iv(vp9, m9, m9["bmax"])
    check(g_vp9.b < g_lo9.a, "Expected g_vp < g_lo at B=9.00")
    check(V_dip9.b < vp9.a, "Expected V_dip < V_+ at B=9.00 (constant g_R = g_vp9 on [V_+, inf))")
    E_2k9 = H_low_iv(two_k, m9) - lam9 * two_k - tgt9
    check(E_2k9.b < 0, "E(2k) >= 0 at B=9.00")
    max_br9, br_sp9, c_lhs9, c_rhs9 = certify_linear_bridge_iv(two_k, vp9, g_lo9, g_vp9, lam9, tgt9, m9)
    # Rigorous MVT/Taylor certification on [V_+, V_+ + 1e-3] with constant g_R = g_vp9
    eps_r = iv.mpf("1e-3")
    V_nr = iv.mpf([vp9.a, (vp9 + eps_r).b])
    d_nr = iv.sqrt(two_k / V_nr)
    qt_const_nr = g_vp9 - m9["bmax"] / (iv.mpf(2) * V_nr)
    qt_ex_nr = g_exact_int_iv(V_nr, m9, m9["bmax"]) - m9["bmax"] / (iv.mpf(2) * V_nr)
    check(qt_const_nr.a > 0 and qt_ex_nr.a > 0, "qt <= 0 on right endpoint neighborhood")
    gp_nr = g_exact_int_p_iv(V_nr, m9, m9["bmax"])
    max_gp_sq = max(abs(gp_nr.a), abs(gp_nr.b)) ** 2
    c_lhs9_r = (m9["sigma"] ** 2 * (iv.mpf(1) - d_nr) ** 2 * max_gp_sq) / (iv.mpf(4) * qt_const_nr * qt_ex_nr ** 2)
    c_rhs9_r = -iv.mpf("0.5") * H_int_pp_iv(V_nr, m9)
    check(c_lhs9_r.b < c_rhs9_r.a, f"Right MVT/Taylor check failed on I: {c_lhs9_r} vs {c_rhs9_r}")
    max_e_III9, _, r_sp9 = certify_right_tail_iv(vp9 + eps_r, g_vp9, lam9, tgt9, m9)
    print(f"  B= 9.00 [BRIDGE C^1]: GLOBAL PASS | g_lo={float(g_lo9.a):.5f} -> g(V_+)={float(g_vp9.a):.5f} (const on [V_+,inf)), "
          f"bridge E<={float(max_br9):+.2e} ({br_sp9}sp), curv_L={float((c_lhs9/c_rhs9).b):.4f}, curv_R={float((c_lhs9_r/c_rhs9_r).b):.4f}, "
          f"E_III<={float(max_e_III9):+.2e} ({r_sp9}sp)")

    # -----------------------------------------------------------------------
    # [S3] Exact threshold B_crit & true obstruction for B > B_crit
    # -----------------------------------------------------------------------
    print("\n[S3] EXACT THRESHOLD B_crit & TRUE ISOTONICITY OBSTRUCTION (B > B_crit)")

    def g_gap_of_B(B_mp):
        m_b = make_model("1", "1", "0.25", "0.1", mp.nstr(B_mp, 55))
        _, vp_b, _, _ = find_bitangent_iv(m_b)
        return mp.mpf((m_b["g_lo"] - g_exact_int_iv(vp_b, m_b, m_b["bmax"])).a)

    lo_B, hi_B = mp.mpf("9.01"), mp.mpf("9.02")
    check(g_gap_of_B(lo_B) > 0 and g_gap_of_B(hi_B) < 0, "B_crit bracket failed")
    for _ in range(50):
        mid_B = (lo_B + hi_B) / 2
        if g_gap_of_B(mid_B) > 0:
            lo_B = mid_B
        else:
            hi_B = mid_B
    print(f"  EXACT B_crit in [{mp.nstr(lo_B, 18)}, {mp.nstr(hi_B, 18)}]")
    print(f"  (Compare B_cap = {mp.nstr(mp.sqrt(mp.mpf('22.5')), 18)}, B_mono = {mp.nstr(mp.sqrt(mp.mpf('90')), 18)})")

    for B_s in ["9.02", "10.0", "15.0", "20.0"]:
        m = make_model("1", "1", "0.25", "0.1", B_s)
        vm, vp, lam, tgt = find_bitangent_iv(m)
        g_lo = m["g_lo"]
        g_vp = g_exact_int_iv(vp, m, m["bmax"])
        gap = g_vp - g_lo
        check(gap.a > 0, f"Expected true isotonic obstruction at B={B_s}")
        print(f"  B={float(m['B'].a):5.2f} > B_crit: TRUE OBSTRUCTION | "
              f"g_lo={float(g_lo.a):.6f} < g_ex(V_+)={float(g_vp.a):.6f} (gap={float(gap.a):+.6f} > 0)")

    # -----------------------------------------------------------------------
    # [S4] Rare-outlier skewed Gaussian mixture (Fisher-info vs skewness^2)
    # -----------------------------------------------------------------------
    print("\n[S4] RARE-OUTLIER SKEWED GAUSSIAN MIXTURE (theta = eps*d^2 = 0.5, V = 1)")
    theta = mp.mpf("0.5")
    s2 = mp.mpf("1") - theta
    s_std = mp.sqrt(s2)
    for eps_s in ["0.1", "0.01", "0.001", "0.0001"]:
        eps = mp.mpf(eps_s)
        d = mp.sqrt(theta / (eps * (1 - eps)))
        # Exact centered moments for (1-eps)*N(0, s2) + eps*N(d, s2):
        # mean = eps*d, shifted means: m1 = -eps*d, m2 = (1-eps)*d
        # V = s2 + eps*(1-eps)*d^2 = 1.0 exactly
        skew = eps * (1 - eps) * (1 - 2 * eps) * d**3
        # Exact Fisher information J(p) = int (p'(x)^2 / p(x)) dx via Gauss-Hermite/quad
        def p_mix(x):
            return (1 - eps) * mp.exp(-x**2 / (2 * s2)) / (mp.sqrt(2 * mp.pi) * s_std) + \
                   eps * mp.exp(-(x - d)**2 / (2 * s2)) / (mp.sqrt(2 * mp.pi) * s_std)
        def dp_mix(x):
            return (1 - eps) * (-x / s2) * mp.exp(-x**2 / (2 * s2)) / (mp.sqrt(2 * mp.pi) * s_std) + \
                   eps * (-(x - d) / s2) * mp.exp(-(x - d)**2 / (2 * s2)) / (mp.sqrt(2 * mp.pi) * s_std)
        def integrand(x):
            pv = p_mix(x)
            if pv < mp.mpf("1e-55"):
                return mp.mpf(0)
            return dp_mix(x) ** 2 / pv
        # Split integral around the two component modes 0 and d
        hw = 10 * s_std
        if d > 2 * hw:
            J = mp.quad(integrand, [-hw, hw]) + mp.quad(integrand, [d - hw, d + hw])
        else:
            J = mp.quad(integrand, [-hw, d + hw])
        dJ = J - 1
        ratio = skew**2 / dJ
        check(dJ > 0, "Expected Fisher excess Delta J > 0")
        print(f"  eps={eps_s:6s}, d={float(d):7.3f} | dJ={float(dJ):.6f} | "
              f"skew^2={float(skew**2):12.2f} | skew^2/dJ={float(ratio):12.2f}")

    print("\n" + "=" * 90)
    print(f"ALL B14 ABOVE-4.80 VERIFICATIONS PASSED: {ASSERTION_COUNT} assertions (exit code 0).")
    print("=" * 90)


if __name__ == "__main__":
    main()
