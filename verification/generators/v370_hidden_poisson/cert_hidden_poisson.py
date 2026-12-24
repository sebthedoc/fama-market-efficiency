#!/usr/bin/env python3
"""Self-contained outward-rounded mpmath.iv interval certificate for
hidden-entry floor constants in Edition v36.0 / Section A.6:
  1. c_*, u_+(e_*), e_*, H_*, L_*(1) = 1 - H_*, and z_{1/3} = sqrt(3 H_* / 2)
  2. L_infinity(1) = 1 - sup { A u_+(-log(1-A)/sqrt(A)) : 0 < A < 1, e_inf(A) <= 1 }

Every inequality uses outward-rounded interval arithmetic (mpmath.iv) with
explicit monotonicity proofs:
  - For c in (-1, 0]: I_0, I_1, I_2 > 0; u(c) = I_2(c)/I_1(c) is strictly
    decreasing from 1 to 2/3; Phi^2(c) = 2 I_0(c)^2 / I_1(c) is strictly
    increasing from 0 to 1.
  - Therefore u_+(e) (the inverse of sqrt(Phi^2) on (-1, 0]) is strictly
    decreasing on [0, 1].
  - Near c = 0, power series with rigorous geometric tail bounds avoid
    cancellation in the closed forms.
  - e_inf(A) = -log(1-A)/sqrt(A) = sum_{k>=1} A^{k-1/2}/k is strictly
    increasing from 0 to +inf on (0, 1), so the feasible domain is (0, A_max]
    where e_inf(A_max) = 1.
  - On any subinterval [A_1, A_2] subset (0, A_max]:
      * If F'(A) > 0 on [A_1, A_2], sup F = F(A_2).
      * If F'(A) < 0 on [A_1, A_2], sup F = F(A_1).
      * Otherwise, F(A) <= A_2 * u_+(e_inf(A_1)) by monotonicity of A and u_+.
    Combined with a verified interior point evaluation F(A_*) <= sup F, this
    encloses sup F and hence L_inf(1) = 1 - sup F rigorously.
"""
import sys
if not __debug__:
    sys.exit("run without -O: the tests of this program are assert statements")
from mpmath import mp, iv, mpf

mp.dps = 60
iv.dps = 60


def iv_I012_closed(c):
    """Outward-rounded (I_0, I_1, I_2) for c in (-1, 0) away from 0."""
    c = iv.mpf(c)
    L = iv.log(iv.mpf(1) + c)
    c2 = c * c
    c3 = c2 * c
    i0 = (c - L) / c2
    i1 = (L - c / (iv.mpf(1) + c)) / c2
    i2 = (c - iv.mpf(2) * L + c / (iv.mpf(1) + c)) / c3
    return i0, i1, i2


def iv_I012_series(c, terms=120):
    """Outward-rounded (I_0, I_1, I_2) for c in [-0.5, 0] via nonnegative series
    with rigorous geometric tail bounds:
      I_0(c) = sum_{k>=0} (-c)^k / (k+2)
      I_1(c) = sum_{k>=0} (k+1)(-c)^k / (k+2)
      I_2(c) = sum_{k>=0} (k+1)(-c)^k / (k+3)
    """
    c = iv.mpf(c)
    t = -c
    if t.a < 0 or t.b > iv.mpf("0.5").b:
        raise ValueError("series helper requires c in [-0.5, 0]")
    s0 = iv.mpf(0)
    s1 = iv.mpf(0)
    s2 = iv.mpf(0)
    tk = iv.mpf(1)
    for k in range(terms):
        s0 += tk / iv.mpf(k + 2)
        kp1 = iv.mpf(k + 1)
        s1 += kp1 * tk / iv.mpf(k + 2)
        s2 += kp1 * tk / iv.mpf(k + 3)
        tk *= t
    # Geometric remainder bounds using upper endpoint t_hi <= 1/2
    t_hi = iv.mpf(t.b)
    denom = iv.mpf(1) - t_hi
    tk_hi = t_hi ** terms
    # I_0 tail: sum_{k>=K} t^k/(k+2) <= t^K / ((K+2)(1-t))
    r0 = tk_hi / (iv.mpf(terms + 2) * denom)
    # I_1 tail: (k+1)/(k+2) < 1, so sum_{k>=K} (k+1)/(k+2) t^k <= t^K / (1-t)
    r1 = tk_hi / denom
    # I_2 tail: (k+1)/(k+3) < 1, so sum_{k>=K} (k+1)/(k+3) t^k <= t^K / (1-t)
    r2 = tk_hi / denom
    return (
        iv.mpf([s0.a, (s0 + r0).b]),
        iv.mpf([s1.a, (s1 + r1).b]),
        iv.mpf([s2.a, (s2 + r2).b]),
    )


def iv_I012(c):
    """Dispatch between closed form and power series to avoid cancellation near 0."""
    c_iv = iv.mpf(c)
    if c_iv.a >= mpf("-0.5") and c_iv.b <= mpf("0"):
        return iv_I012_series(c_iv)
    return iv_I012_closed(c_iv)


def iv_u_phi2(c):
    """Return outward-rounded (u(c), Phi^2(c), I_0(c)) for c in (-1, 0]."""
    i0, i1, i2 = iv_I012(c)
    u = i2 / i1
    phi2 = iv.mpf(2) * i0 * i0 / i1
    return u, phi2, i0


def iv_c_interval_for_e(e_iv, tol=mpf("1e-35")):
    """Return an iv.mpf interval C = [c_lo, c_hi] containing c_+(e) for all e in e_iv,
    where Phi^2(c_+(e)) = e^2 on c in (-1, 0]."""
    e2 = e_iv * e_iv
    e2_lo = e2.a
    e2_hi = e2.b

    # Find c_lo in (-1, 0) with Phi^2(c_lo).b < e2_lo => c_lo < c_+(e)
    if e2_lo <= 0:
        c_lo = mpf(-1)
    else:
        lo, hi = mpf("-0.999999999999"), mpf("0")
        while iv_u_phi2(lo)[1].b >= e2_lo:
            lo = (mpf(-1) + lo) / 2
        for _ in range(250):
            mid = (lo + hi) / 2
            if iv_u_phi2(mid)[1].b < e2_lo:
                lo = mid
            else:
                hi = mid
            if hi - lo < tol:
                break
        c_lo = lo

    # Find c_hi in (-1, 0] with Phi^2(c_hi).a > e2_hi => c_hi > c_+(e)
    if e2_hi >= 1:
        c_hi = mpf(0)
    else:
        lo, hi = mpf("-0.999999999999"), mpf("0")
        for _ in range(250):
            mid = (lo + hi) / 2
            if iv_u_phi2(mid)[1].a > e2_hi:
                hi = mid
            else:
                lo = mid
            if hi - lo < tol:
                break
        c_hi = hi

    return iv.mpf([c_lo, c_hi])


def iv_u_plus(e_iv, tol=mpf("1e-35")):
    """Outward-rounded enclosure of u_+(e) for e in e_iv subset [0, 1]."""
    C = iv_c_interval_for_e(e_iv, tol=tol)
    # Since u(c) is strictly decreasing on (-1, 0]:
    #   u(C.b).a <= u_+(e) <= u(C.a).b
    u_lo = iv_u_phi2(C.b)[0].a
    u_hi = mpf(1) if C.a <= -1 else iv_u_phi2(C.a)[0].b
    return iv.mpf([u_lo, u_hi]), C


def iv_e_inf(A):
    """Outward-rounded enclosure of e_inf(A) = -log(1-A)/sqrt(A) for A in (0, 1)."""
    A = iv.mpf(A)
    return -iv.log(iv.mpf(1) - A) / iv.sqrt(A)


def iv_F_deriv_enclosure(A_iv, tol=mpf("1e-30")):
    """Outward-rounded enclosure of F'(A) on A_iv subset (0, A_max),
    where F(A) = A u_+(e_inf(A)).

    Derivation:
      (Phi^2)'(u) = 2 c I_0(c), and Phi^2(u) = e_inf(A)^2,
      so du/dA = e_inf(A) e_inf'(A) / (c I_0(c)),
      with e_inf'(A) = [2A - (1-A)(-log(1-A))] / [2 A^{3/2} (1-A)].
      Hence F'(A) = u + e_inf(A) [2A - (1-A)(-log(1-A))] / [2 c I_0(c) sqrt(A)(1-A)].
    """
    A = iv.mpf(A_iv)
    L = -iv.log(iv.mpf(1) - A)
    sqA = iv.sqrt(A)
    e = L / sqA
    # Since e_inf is strictly increasing, e_iv = [e_inf(A.a).a, e_inf(A.b).b]
    e_lo = iv_e_inf(A.a).a
    e_hi = iv_e_inf(A.b).b
    e_tight = iv.mpf([e_lo, e_hi])
    u, C = iv_u_plus(e_tight, tol=tol)
    if C.b >= 0 or C.a <= -1:
        # Derivative formula singular at c=0 or c=-1
        return iv.mpf([-mp.inf, mp.inf])
    # I_0(c) is strictly decreasing in c on (-1, 0]
    i0_lo = iv_u_phi2(C.b)[2].a
    i0_hi = iv_u_phi2(C.a)[2].b
    i0 = iv.mpf([i0_lo, i0_hi])
    num = e_tight * (iv.mpf(2) * A - (iv.mpf(1) - A) * L)
    den = iv.mpf(2) * C * i0 * sqA * (iv.mpf(1) - A)
    return u + num / den


def certify_hidden_floor_constants():
    """Certify c_*, u_*, e_*, H_*, L_*(1), and z_{1/3}."""
    # h(c) = 1 + 2 c u(c) is strictly increasing on (-1, 0] with unique zero c_*.
    def iv_h(c):
        u, _, _ = iv_u_phi2(c)
        return iv.mpf(1) + iv.mpf(2) * iv.mpf(c) * u

    lo, hi = mpf("-0.8"), mpf("-0.4")
    assert iv_h(lo).b < 0 and iv_h(hi).a > 0, "bracket failed for c_*"
    for _ in range(180):
        mid = (lo + hi) / 2
        val = iv_h(mid)
        if val.b < 0:
            lo = mid
        elif val.a > 0:
            hi = mid
        else:
            break
    c_star = iv.mpf([lo, hi])
    assert iv_h(c_star.a).b < 0 and iv_h(c_star.b).a > 0, "c_* enclosure verification failed"

    # Rigorous enclosures from c_star:
    # u_* = -1/(2 c_*), I_0(c_*) enclosed via monotonicity, e_* = sqrt(I_0(c_*)),
    # H_* = -I_0(c_*)/(2 c_*), L_*(1) = 1 - H_* (valid since e_* < 1),
    # z_{1/3} = sqrt(3 H_* / 2).
    u_star = iv.mpf(-1) / (iv.mpf(2) * c_star)
    i0_lo = iv_u_phi2(c_star.b)[2].a
    i0_hi = iv_u_phi2(c_star.a)[2].b
    i0_star = iv.mpf([i0_lo, i0_hi])
    e_star = iv.sqrt(i0_star)
    H_star = -i0_star / (iv.mpf(2) * c_star)
    assert e_star.b < 1, "expected e_* < 1 so L_*(1) = 1 - H_*"
    L_star_1 = iv.mpf(1) - H_star
    z_third = iv.sqrt(iv.mpf(3) * H_star / iv.mpf(2))
    assert z_third.a > e_star.b, "expected z_{1/3} > e_*"
    # Cross-check: at c_*, u_* = I_2/I_1 and H_* = e_*^2 * u_*
    u_from_c = iv.mpf([iv_u_phi2(c_star.b)[0].a, iv_u_phi2(c_star.a)[0].b])
    assert not (u_star.b < u_from_c.a or u_from_c.b < u_star.a), "u_* mismatch"
    return {
        "c_star": c_star,
        "u_star": u_star,
        "e_star": e_star,
        "H_star": H_star,
        "L_star_1": L_star_1,
        "z_third": z_third,
    }


def certify_A_max():
    """Certify unique root A_max in (0, 1) of e_inf(A) = 1."""
    lo, hi = mpf("0.5"), mpf("0.7")
    assert iv_e_inf(lo).b < 1 and iv_e_inf(hi).a > 1
    for _ in range(180):
        mid = (lo + hi) / 2
        val = iv_e_inf(mid)
        if val.b < 1:
            lo = mid
        elif val.a > 1:
            hi = mid
        else:
            break
    return iv.mpf([lo, hi])


def certify_L_inf_1(A_max):
    """Certify L_inf(1) = 1 - sup_{A in (0, A_max]} F(A) using branch-and-bound
    with rigorous derivative pruning."""
    # First certify a strict lower bound on sup F using a point near the maximizer.
    # On (0, A_max], F'(A) = 0 near A = 0.453. Find a tight bracket for A_opt by
    # bisection on F'(A).
    lo, hi = mpf("0.40"), mpf("0.50")
    assert iv_F_deriv_enclosure(lo, tol=mpf("1e-25")).a > 0
    assert iv_F_deriv_enclosure(hi, tol=mpf("1e-25")).b < 0
    for _ in range(100):
        mid = (lo + hi) / 2
        d = iv_F_deriv_enclosure(mid, tol=mpf("1e-35"))
        if d.a > 0:
            lo = mid
        elif d.b < 0:
            hi = mid
        else:
            break
    A_opt_mid = (lo + hi) / 2
    e_opt = iv_e_inf(A_opt_mid)
    assert e_opt.b < 1, "sample point must be strictly feasible"
    u_opt, _ = iv_u_plus(e_opt, tol=mpf("1e-35"))
    F_opt_iv = iv.mpf(A_opt_mid) * u_opt
    sup_lo = F_opt_iv.a

    # Now rigorously upper-bound sup F on the entire domain (0, A_max.b]
    # 1. Left tail (0, 0.35]: F(A) <= A <= 0.35 < sup_lo
    A_left = mpf("0.35")
    assert A_left < sup_lo, "left tail bound failed"

    # Pad the critical bracket by eps so verify_sign stays well away from the root
    eps = mpf("1e-18")
    crit_lo = lo - eps
    crit_hi = hi + eps

    # 2. Region [0.35, crit_lo]: verify F' > 0 across entire interval by bisection
    def verify_sign(a, b, want_pos):
        stack = [(a, b)]
        cells = 0
        while stack:
            x, y = stack.pop()
            cells += 1
            d = iv_F_deriv_enclosure(iv.mpf([x, y]), tol=mpf("1e-35"))
            if want_pos and d.a > 0:
                continue
            if (not want_pos) and d.b < 0:
                continue
            if cells > 2000 or y - x < mpf("1e-30"):
                raise RuntimeError(f"sign verification failed on [{x}, {y}]: d={d}")
            m = (x + y) / 2
            stack.append((x, m))
            stack.append((m, y))
        return cells

    left_cells = verify_sign(A_left, crit_lo, want_pos=True)
    # 3. Region [crit_hi, A_right]: verify F' < 0; and handle the right tail
    #    [A_right, A_max.b] directly via F(A) <= A_max.b * u_+(e_inf(A_right)).
    A_right = mpf("0.505")
    assert A_right < A_max.a, f"A_right={A_right} >= A_max.a={A_max.a}"
    right_cells = verify_sign(crit_hi, A_right, want_pos=False)

    # On [A_right, A_max.b], A <= A_max.b and u_+(e_inf(A)) <= u_+(e_inf(A_right)).
    u_right, _ = iv_u_plus(iv.mpf([iv_e_inf(A_right).a, iv_e_inf(A_right).a]), tol=mpf("1e-30"))
    right_tail_ub = (iv.mpf(A_max.b) * u_right).b
    assert right_tail_ub < sup_lo, f"right tail bound {right_tail_ub} >= {sup_lo}"

    # 4. On the critical bracket [crit_lo, crit_hi], F(A) <= crit_hi * u_+(e_inf(crit_lo))
    e_lo_crit = iv_e_inf(crit_lo)
    u_hi_crit, _ = iv_u_plus(iv.mpf([e_lo_crit.a, e_lo_crit.a]), tol=mpf("1e-35"))
    sup_hi = (iv.mpf(crit_hi) * u_hi_crit).b
    assert sup_hi >= sup_lo

    sup_F = iv.mpf([sup_lo, sup_hi])
    L_inf_1 = iv.mpf(1) - sup_F
    return {
        "A_max": A_max,
        "A_opt": iv.mpf([lo, hi]),
        "crit_bracket": iv.mpf([crit_lo, crit_hi]),
        "sup_F": sup_F,
        "L_inf_1": L_inf_1,
        "left_cells": left_cells,
        "right_cells": right_cells,
        "right_tail_ub": right_tail_ub,
    }


def fmt(x, dps=22):
    lo_s = mp.nstr(mpf(x.a), dps)
    hi_s = mp.nstr(mpf(x.b), dps)
    return f"[{lo_s}, {hi_s}]"


def main():
    print("Outward-rounded mpmath.iv certificate (mp.dps=60, iv.dps=60)")
    print("=" * 68)

    c_res = certify_hidden_floor_constants()
    print("\n1. Unconditional hidden-entry floor constants (Section A.6)")
    print(f"   c_*      in {fmt(c_res['c_star'], 22)}")
    print(f"   u_+(e_*) in {fmt(c_res['u_star'], 22)}")
    print(f"   e_*      in {fmt(c_res['e_star'], 22)}")
    print(f"   H_*      in {fmt(c_res['H_star'], 22)}")
    print(f"   L_*(1)   in {fmt(c_res['L_star_1'], 22)}")
    print(f"   z_{{1/3}}  in {fmt(c_res['z_third'], 22)}")

    # Verify reported targets rigorously
    ok_H_ub = c_res["H_star"].b < iv.mpf("0.72790").a
    ok_H_lb = c_res["H_star"].a > iv.mpf("0.72788").b
    ok_L_star = (
        c_res["L_star_1"].a > iv.mpf("0.2721116296").b
        and c_res["L_star_1"].b < iv.mpf("0.2721116298").a
    )
    ok_z_third = (
        c_res["z_third"].a > iv.mpf("1.044907916").b
        and c_res["z_third"].b < iv.mpf("1.044907918").a
    )
    print(f"   CHECK 0.72788 < H_* < 0.72790 : {'PASS' if (ok_H_ub and ok_H_lb) else 'FAIL'}")
    print(f"   CHECK L_*(1) ~ 0.2721116297   : {'PASS' if ok_L_star else 'FAIL'}")
    print(f"   CHECK z_{{1/3}} ~ 1.044907917   : {'PASS' if ok_z_third else 'FAIL'}")

    A_max = certify_A_max()
    p_res = certify_L_inf_1(A_max)
    print("\n2. Poisson pool floor L_infinity(1) (Section A.6, Table hf:tab:floors)")
    print(f"   A_max    in {fmt(p_res['A_max'], 22)}")
    print(f"   A_opt    in {fmt(p_res['A_opt'], 22)}")
    print(f"   sup F    in {fmt(p_res['sup_F'], 22)}")
    print(f"   L_inf(1) in {fmt(p_res['L_inf_1'], 22)}")
    print(f"   Pruned left  [0.35, crit_lo] : {p_res['left_cells']} cells (F' > 0)")
    print(f"   Pruned right [crit_hi, 0.505] : {p_res['right_cells']} cells (F' < 0)")
    print(f"   Right tail [0.505, A_max.b]   : F <= {mp.nstr(mpf(p_res['right_tail_ub']), 10)} < sup_F.a")

    ok_Linf_target = p_res["L_inf_1"].a > iv.mpf("0.611").b
    ok_Linf_tight = (
        p_res["L_inf_1"].a > iv.mpf("0.6115752342").b
        and p_res["L_inf_1"].b < iv.mpf("0.6115752344").a
    )
    print(f"   CHECK L_inf(1) > 0.611          : {'PASS' if ok_Linf_target else 'FAIL'}")
    print(f"   CHECK L_inf(1) ~ 0.6115752343   : {'PASS' if ok_Linf_tight else 'FAIL'}")

    all_ok = ok_H_ub and ok_H_lb and ok_L_star and ok_z_third and ok_Linf_target and ok_Linf_tight
    print("\n" + ("ALL CHECKS PASSED" if all_ok else "FAILED"))
    raise SystemExit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
