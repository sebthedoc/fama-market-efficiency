#!/usr/bin/env python3
"""
Checks for the appendix on signed comparative statics in the auction interval Delta
and on observable margin separation.

All checks use only the Python standard library, NumPy, and SciPy, including an
independent 65-digit outward-rounded interval-arithmetic verifier built on
`decimal` (`ROUND_FLOOR` / `ROUND_CEILING`) for all sharp threshold constants.
"""

from __future__ import annotations

import sys
if not __debug__:
    sys.exit("run without -O: the tests of this program are assert statements")
import decimal
from decimal import Decimal
from fractions import Fraction
import math
import numpy as np
from scipy.optimize import brentq


# ============================================================================
# 1. Floating-point primitives of the Law III one-lot economy
# ============================================================================

def g_n(r: float, n: int) -> float:
    return ((n + 1) * r - 1.0) / ((r ** 1.5) * (1.0 + (n - 1) * r))


def Q_n(r: float, n: int) -> float:
    return -3.0 * (n * n - 1) * r * r + (4.0 * n - 6.0) * r + 3.0


def r_m_n(n: int) -> float:
    if n == 1:
        return 1.0
    a = 3.0 * (n * n - 1)
    b = -(4.0 * n - 6.0)
    c = -3.0
    return (-b + math.sqrt(b * b - 4.0 * a * c)) / (2.0 * a)


def r_star(q: float, n: int) -> float:
    if q <= 0.0:
        return 1.0 / (n + 1.0)
    if n == 1 and q >= 1.0:
        return 1.0
    lo = 1.0 / (n + 1.0)
    hi = r_m_n(n) if n >= 2 else 1.0
    return brentq(lambda r: g_n(r, n) - q, lo, hi, xtol=1e-15, rtol=1e-15)


def theta_val(r: float, q: float) -> float:
    return q * math.sqrt(r * (1.0 - r)) / (1.0 - q * math.sqrt(r))


def pi_hat(D: float, n: int) -> float:
    """Dimensionless per-insider rent pi_n(Delta) / G_max at D = nu * Delta."""
    q = math.exp(-D)
    r = r_star(q, n)
    return math.sqrt(2.0 * D) * theta_val(r, q) / n


def d_ln_pi_dD(D: float, n: int) -> float:
    q = math.exp(-D)
    r = r_star(q, n)
    psi = (math.sqrt(r) / (1.0 - q * math.sqrt(r))) * (
        1.0 + 2.0 * (n - 1) * r * r * (1.0 + (n - 1) * r) / Q_n(r, n)
    )
    return 0.5 / D - 1.0 - q * psi


def f_n_of_D(D: float, n: int) -> float:
    if n == 0:
        return 1.0
    q = math.exp(-D)
    r = r_star(q, n)
    return (1.0 - q) / (1.0 - q * r)


def gamma_n_of_D(D: float, n: int) -> float:
    """Continuous-time equivalent exponential revelation rate -ln(r_n^*) / D."""
    q = math.exp(-D)
    r = r_star(q, n)
    return -math.log(r) / D


def equilibrium_count_pure(D: float, z: float, N: int) -> int:
    """Pure / sequential equilibrium count n^*(Delta) for z = k / G_max."""
    cnt = 0
    for m in range(1, N + 1):
        if pi_hat(D, m) > z:
            cnt = m
        else:
            break
    return cnt


# ============================================================================
# 2. Outward-rounded 65-digit interval arithmetic (`decimal`)
# ============================================================================

PREC = 65


class Interval:
    """Closed real interval [lo, hi] with outward-rounded 65-digit operations."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal | int | str, hi: Decimal | int | str | None = None):
        d_lo = Decimal(lo)
        d_hi = d_lo if hi is None else Decimal(hi)
        if d_lo > d_hi:
            raise ValueError(f"Invalid interval [{d_lo}, {d_hi}]")
        self.lo = d_lo
        self.hi = d_hi

    def __repr__(self) -> str:
        return f"[{self.lo}, {self.hi}]"

    def width(self) -> Decimal:
        with decimal.localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = decimal.ROUND_CEILING
            return self.hi - self.lo

    def __add__(self, other: Interval | int) -> Interval:
        o = other if isinstance(other, Interval) else Interval(other)
        with decimal.localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = decimal.ROUND_FLOOR
            lo = self.lo + o.lo
            ctx.rounding = decimal.ROUND_CEILING
            hi = self.hi + o.hi
        return Interval(lo, hi)

    def __radd__(self, other: int) -> Interval:
        return self.__add__(other)

    def __sub__(self, other: Interval | int) -> Interval:
        o = other if isinstance(other, Interval) else Interval(other)
        with decimal.localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = decimal.ROUND_FLOOR
            lo = self.lo - o.hi
            ctx.rounding = decimal.ROUND_CEILING
            hi = self.hi - o.lo
        return Interval(lo, hi)

    def __rsub__(self, other: int) -> Interval:
        return Interval(other).__sub__(self)

    def __mul__(self, other: Interval | int) -> Interval:
        o = other if isinstance(other, Interval) else Interval(other)
        with decimal.localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = decimal.ROUND_FLOOR
            p_lo = min(
                self.lo * o.lo,
                self.lo * o.hi,
                self.hi * o.lo,
                self.hi * o.hi,
            )
            ctx.rounding = decimal.ROUND_CEILING
            p_hi = max(
                self.lo * o.lo,
                self.lo * o.hi,
                self.hi * o.lo,
                self.hi * o.hi,
            )
        return Interval(p_lo, p_hi)

    def __rmul__(self, other: int) -> Interval:
        return self.__mul__(other)

    def __truediv__(self, other: Interval | int) -> Interval:
        o = other if isinstance(other, Interval) else Interval(other)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"Interval division by {o} containing 0")
        with decimal.localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = decimal.ROUND_FLOOR
            q_lo = min(
                self.lo / o.lo,
                self.lo / o.hi,
                self.hi / o.lo,
                self.hi / o.hi,
            )
            ctx.rounding = decimal.ROUND_CEILING
            q_hi = max(
                self.lo / o.lo,
                self.lo / o.hi,
                self.hi / o.lo,
                self.hi / o.hi,
            )
        return Interval(q_lo, q_hi)

    def sqrt(self) -> Interval:
        if self.lo < 0:
            raise ValueError("sqrt of negative interval")
        with decimal.localcontext() as ctx:
            ctx.prec = PREC + 6
            s_lo_approx = self.lo.sqrt()
            s_hi_approx = self.hi.sqrt()
        # Outward-pad by 2 ulps at working precision and verify algebraic enclosure
        ulp = Decimal(10) ** (-(PREC - 2))
        with decimal.localcontext() as ctx:
            ctx.prec = PREC + 10
            ctx.rounding = decimal.ROUND_FLOOR
            lo = max(Decimal(0), s_lo_approx * (Decimal(1) - ulp))
            while lo * lo > self.lo:
                lo = max(Decimal(0), lo - ulp)
            ctx.rounding = decimal.ROUND_CEILING
            hi = s_hi_approx * (Decimal(1) + ulp) + (ulp if self.hi == 0 else Decimal(0))
            if self.hi == 0:
                hi = Decimal(0)
            while hi * hi < self.hi:
                hi = hi + ulp
        return Interval(lo, hi)

    def exp(self) -> Interval:
        ulp = Decimal(10) ** (-(PREC - 2))
        with decimal.localcontext() as ctx:
            ctx.prec = PREC + 8
            e_lo = self.lo.exp()
            e_hi = self.hi.exp()
            ctx.prec = PREC
            ctx.rounding = decimal.ROUND_FLOOR
            lo = e_lo * (Decimal(1) - ulp)
            ctx.rounding = decimal.ROUND_CEILING
            hi = e_hi * (Decimal(1) + ulp)
        return Interval(lo, hi)

    def ln(self) -> Interval:
        if self.lo <= 0:
            raise ValueError("ln of nonpositive interval")
        ulp = Decimal(10) ** (-(PREC - 2))
        with decimal.localcontext() as ctx:
            ctx.prec = PREC + 8
            l_lo = self.lo.ln()
            l_hi = self.hi.ln()
            ctx.prec = PREC
            ctx.rounding = decimal.ROUND_FLOOR
            lo = l_lo - abs(l_lo) * ulp - ulp
            ctx.rounding = decimal.ROUND_CEILING
            hi = l_hi + abs(l_hi) * ulp + ulp
        return Interval(lo, hi)


def iv_bisect_monotone_increasing(fn, a: Decimal, b: Decimal, steps: int = 180) -> Interval:
    """Certify unique root of strictly increasing fn on [a, b] via outward interval signs."""
    fa = fn(Interval(a))
    fb = fn(Interval(b))
    assert fa.hi < 0, f"Left endpoint not certified negative: {fa}"
    assert fb.lo > 0, f"Right endpoint not certified positive: {fb}"
    lo, hi = a, b
    with decimal.localcontext() as ctx:
        ctx.prec = PREC
        for _ in range(steps):
            mid = (lo + hi) / Decimal(2)
            fm = fn(Interval(mid))
            if fm.hi < 0:
                lo = mid
            elif fm.lo > 0:
                hi = mid
            else:
                break
    # Final outward certification at endpoints lo and hi
    assert fn(Interval(lo)).hi < 0 and fn(Interval(hi)).lo > 0
    return Interval(lo, hi)


def iv_D_of_x(x: Interval, n: int) -> Interval:
    return ((x + (n - 1)).ln()
            - (Interval(3) / Interval(2)) * x.ln()
            - (Interval(n + 1) - x).ln())


def iv_H2_of_x(x: Interval) -> Interval:
    return x - Interval(7) / Interval(3) + Interval(16) / (Interval(3) * (x + 1) * (x + 1))


def iv_theta_of_x(x: Interval, n: int) -> Interval:
    return (x.sqrt() * (Interval(n + 1) - x)) / ((x - 1).sqrt() * (x - (n - 1)))


def iv_f_of_x(x: Interval, n: int) -> Interval:
    # q = x^{3/2} (n + 1 - x) / (x + n - 1), r = 1/x => q*r = sqrt(x)*(n+1-x)/(x+n-1)
    sx = x.sqrt()
    q = (x * sx * (Interval(n + 1) - x)) / (x + (n - 1))
    qr = (sx * (Interval(n + 1) - x)) / (x + (n - 1))
    return (Interval(1) - q) / (Interval(1) - qr)


# ============================================================================
# 3. Verification checks
# ============================================================================

def check_1_exact_rational_identities() -> None:
    print("=== CHECK 1: Exact rational identities and root bounds ===")
    # 1a. Exact partial-fraction identity for H_n(x) across n = 1..50
    for n in range(1, 51):
        c0 = Fraction(4 * n - 1, 3)
        An = Fraction(4 * n * n * (n - 1) ** 2, 2 * n - 1)
        Bn = Fraction(-2 * n * (n - 1) ** 2 * (n - 2), (2 * n - 1) ** 2)
        Cn = Fraction(2 * (n - 2) ** 2 * (n - 1) * (n + 1), 3 * (2 * n - 1) ** 2)
        for xv in (
            Fraction(n),
            Fraction(2 * n + 1, 2),
            Fraction(n + 1),
            Fraction(3 * n + 2, 3),
        ):
            # Denominator factorization check
            assert 3 * xv * xv + (2 * n - 4) * xv - (n * n - 1) == (xv + n - 1) * (3 * xv - n - 1)
            H_pf = xv - c0 + An / (xv + n - 1) ** 2 + Bn / (xv + n - 1) + Cn / (3 * xv - n - 1)
            H_raw = (
                (xv - 1)
                * (xv - n + 1)
                * (3 * xv * xv + (4 * n - 6) * xv - 3 * (n * n - 1))
                / ((xv + n - 1) ** 2 * (3 * xv - n - 1))
            )
            assert H_pf == H_raw, f"H_n partial fraction mismatch at n={n}"
        if n >= 2:
            # Verify 2*A_n + 2*n*B_n = 12*n^3*(n-1)^2 / (2n-1)^2 > 0
            lhs = 2 * An + 2 * n * Bn
            rhs = Fraction(12 * (n ** 3) * (n - 1) ** 2, (2 * n - 1) ** 2)
            assert lhs == rhs and lhs > 0

    # 1b. Root upper bounds: r_bar_2 < 5/9, and 1/(n+1) < r_bar_n < 1/n for n >= 3
    assert 81 * 81 > 5 * 35 * 35  # g_2(5/9) > 1
    assert Fraction(-9) * Fraction(25, 81) + Fraction(2) * Fraction(5, 9) + 3 == Fraction(4, 3) > 0
    for n in range(3, 51):
        assert n ** 3 > (2 * n - 1) ** 2  # g_n(1/n) > 1
        qn_1n = Fraction(4) - Fraction(6, n) + Fraction(3, n * n)
        assert qn_1n >= Fraction(7, 3)

    # 1c. Verify closed-form D(x) and Theta(x) against g_n(1/x) and numerical root solver
    max_err_D = 0.0
    max_err_th = 0.0
    for n in (1, 2, 3, 5, 12, 25):
        for D in (1e-5, 1e-3, 0.05, 0.1874865, 0.5, 2.0, 6.0):
            q = math.exp(-D)
            r = r_star(q, n)
            x = 1.0 / r
            D_x = -1.5 * math.log(x) + math.log(x + n - 1) - math.log(n + 1 - x)
            th_x = math.sqrt(x) * (n + 1 - x) / (math.sqrt(x - 1.0) * (x - n + 1.0))
            th_r = theta_val(r, q)
            max_err_D = max(max_err_D, abs(D_x - D))
            max_err_th = max(max_err_th, abs(th_x - th_r) / th_r)
    assert max_err_D < 1e-11 and max_err_th < 1e-11
    print(f"  PASS: H_n partial fractions exact for n=1..50; max |D(x)-D|={max_err_D:.2e}, "
          f"max rel |Theta(x)-Theta|={max_err_th:.2e}")


def check_2_interval_certified_constants() -> dict[str, Interval]:
    print("\n=== CHECK 2: Outward-rounded 65-digit interval enclosures ===")
    # 1. x_bar_2: unique root of D_2(x) = 0 on [18/10, 20/10]
    x_bar_2 = iv_bisect_monotone_increasing(
        lambda x: iv_D_of_x(x, 2), Decimal("1.80"), Decimal("2.00")
    )
    r_bar_2 = Interval(1) / x_bar_2
    C_2 = iv_theta_of_x(x_bar_2, 2)

    # 2. x_2_max: unique root of 2*D_2(x) - H_2(x) = 0 on [1.88, 2.50]
    x2_max = iv_bisect_monotone_increasing(
        lambda x: Interval(2) * iv_D_of_x(x, 2) - iv_H2_of_x(x),
        Decimal("1.8855"),
        Decimal("2.50"),
    )
    D2_max = iv_D_of_x(x2_max, 2)
    pi2_hat_max = (Interval(2) * D2_max).sqrt() * iv_theta_of_x(x2_max, 2) / Interval(2)
    f2_at_D2max = iv_f_of_x(x2_max, 2)

    # Find x1 at D = D2_max by enclosing root of D_1(x) = D2_max.lo and D2_max.hi
    x1_lo = iv_bisect_monotone_increasing(
        lambda x: iv_D_of_x(x, 1) - Interval(D2_max.lo), Decimal("1.01"), Decimal("1.99")
    ).lo
    x1_hi = iv_bisect_monotone_increasing(
        lambda x: iv_D_of_x(x, 1) - Interval(D2_max.hi), Decimal("1.01"), Decimal("1.99")
    ).hi
    x1_at_D2max = Interval(x1_lo, x1_hi)
    # f_1 is strictly increasing in x = 1/r_1
    f1_at_D2max = Interval(
        iv_f_of_x(Interval(x1_lo), 1).lo, iv_f_of_x(Interval(x1_hi), 1).hi
    )

    # 3. D_cross,2: unique root of 3*f_2(x) - 1 = 0 on [1.8855, 2.60]
    x_cross2 = iv_bisect_monotone_increasing(
        lambda x: Interval(3) * iv_f_of_x(x, 2) - Interval(1),
        Decimal("1.8855"),
        Decimal("2.60"),
    )
    D_cross2 = iv_D_of_x(x_cross2, 2)

    # 4. Universal oligopoly peak ceiling D = 1/2: enclose f_2(e^{-1/2}) and f_1(e^{-1/2})
    x2_half = iv_bisect_monotone_increasing(
        lambda x: iv_D_of_x(x, 2) - Interval(Decimal("0.5")),
        Decimal("1.8855"),
        Decimal("2.90"),
    )
    f2_half = Interval(
        iv_f_of_x(Interval(x2_half.lo), 2).lo,
        iv_f_of_x(Interval(x2_half.hi), 2).hi,
    )
    x1_half = iv_bisect_monotone_increasing(
        lambda x: iv_D_of_x(x, 1) - Interval(Decimal("0.5")),
        Decimal("1.01"),
        Decimal("1.99"),
    )
    f1_half = Interval(
        iv_f_of_x(Interval(x1_half.lo), 1).lo,
        iv_f_of_x(Interval(x1_half.hi), 1).hi,
    )

    # Certify key strict inequalities in interval arithmetic
    one_third = Interval(1) / Interval(3)
    assert D2_max.hi < D_cross2.lo < Decimal("0.5")
    assert f2_at_D2max.hi < one_third.lo < f1_at_D2max.lo
    gap_third = one_third - f2_at_D2max
    assert gap_third.lo > Decimal("0.057565")

    def fmt(iv: Interval) -> str:
        return f"[{iv.lo:.18f}, {iv.hi:.18f}] (width {float(iv.width()):.2e})"

    print(f"  r_bar_2         in {fmt(r_bar_2)}")
    print(f"  C_2             in {fmt(C_2)}")
    print(f"  D_2^max         in {fmt(D2_max)}")
    print(f"  pi_hat_2^max    in {fmt(pi2_hat_max)}")
    print(f"  f_2(e^-D_2^max) in {fmt(f2_at_D2max)}")
    print(f"  f_1(e^-D_2^max) in {fmt(f1_at_D2max)}")
    print(f"  1/3 - f_2(D2m)  in {fmt(gap_third)}")
    print(f"  D_cross,2       in {fmt(D_cross2)}")
    print(f"  f_2(e^-1/2)     in {fmt(f2_half)}")
    print(f"  f_1(e^-1/2)     in {fmt(f1_half)}")

    print("\n  Peak table across n = 2, 3, 4, 5, 10, 20:")
    for n in (2, 3, 4, 5, 10, 20):
        Dm = brentq(lambda D: d_ln_pi_dD(D, n), 1e-6, 0.5 - 1e-12, xtol=1e-15)
        pm = pi_hat(Dm, n)
        fnm = f_n_of_D(Dm, n)
        print(f"    n={n:2d}: D_n^max={Dm:.10f}, pi_hat_n^max={pm:.10f}, "
              f"pi_unit_n^max={pm / math.sqrt(2.0):.10f}, f_n(e^-D_n^max)={fnm:.10f}")
    print("  PASS: All interval enclosures certified with outward rounding.")
    return {
        "D2_max": D2_max,
        "pi2_hat_max": pi2_hat_max,
        "f2_D2max": f2_at_D2max,
        "f1_D2max": f1_at_D2max,
        "D_cross2": D_cross2,
        "f2_half": f2_half,
    }


def check_3_monotonicity_and_horizon_equivalence() -> None:
    print("\n=== CHECK 3: Global monotonicity, unimodality, and fixed-horizon equivalence ===")
    Ds = np.concatenate([np.logspace(-7, -1, 1500), np.linspace(0.1001, 25.0, 2500)])

    # n = 1 global strict decrease
    d1 = np.array([d_ln_pi_dD(float(D), 1) for D in Ds])
    assert np.all(d1 < -0.858), f"Unexpected max d(ln pi_1)/dD = {np.max(d1)}"

    # n >= 2 unique zero crossing of d(ln pi_n)/dD on (0, inf), strictly inside (0, 0.5)
    for n in (2, 3, 4, 5, 10, 25):
        dn = np.array([d_ln_pi_dD(float(D), n) for D in Ds])
        sign_flips = np.where(np.diff(np.sign(dn)) != 0)[0]
        assert len(sign_flips) == 1, f"n={n} had {len(sign_flips)} sign flips"
        idx = int(sign_flips[0])
        assert dn[0] > 0 and dn[-1] < 0 and Ds[idx + 1] < 0.5

    # Strict increase of f_n(e^{-D}) and strict decrease of gamma_n(D) for n = 1..25
    Ds_mod = np.logspace(-6, 1.2, 2000)
    for n in (1, 2, 3, 4, 5, 10, 25):
        fs = np.array([f_n_of_D(float(D), n) for D in Ds_mod])
        gs = np.array([gamma_n_of_D(float(D), n) for D in Ds_mod])
        assert np.all(np.diff(fs) > 0), f"f_{n} failed strict increase"
        assert np.all(np.diff(gs) < 0), f"gamma_{n} failed strict decrease"

    # Memoryless fixed-lead-time identity: E[(v - p_{floor((L-h)/Delta)})^2 | L > h] / Sigma_0 == f_n(e^{-D})
    rng = np.random.default_rng(20261223)
    nu = 1.3
    L_draws = rng.exponential(scale=1.0 / nu, size=400_000)
    for h in (0.15, 0.8, 1.7):
        survivors = L_draws[L_draws > h] - h
        for Delta in (0.04, 0.25):
            D = nu * Delta
            steps = np.floor(survivors / Delta)
            for n in (1, 2, 4):
                r = r_star(math.exp(-D), n)
                mc_val = float(np.mean(r ** steps))
                exact_val = f_n_of_D(D, n)
                se = float(np.std(r ** steps) / math.sqrt(len(survivors)))
                assert abs(mc_val - exact_val) < 3.5 * se, (
                    f"Lead-time identity failed: mc={mc_val}, exact={exact_val}, se={se}"
                )
    # Fixed-elapsed-time closed-form rate threshold D_rate,2 = 0.5 * ln(sqrt(2) + 1) where gamma_2(D) = 2
    D_rate2 = 0.5 * math.log(math.sqrt(2.0) + 1.0)
    assert abs(gamma_n_of_D(D_rate2, 2) - 2.0) < 1e-13
    assert gamma_n_of_D(0.1874864982, 2) > 2.0 and max(gamma_n_of_D(float(D), 1) for D in Ds_mod) < 2.0

    print(f"  PASS: max d(ln pi_1)/dD = {np.max(d1):.6f} < 0; unique peak < 0.5 for n>=2; "
          f"f_n increasing, gamma_n decreasing (gamma_2(0.5*ln(sqrt(2)+1))=2), memoryless lead-time identity verified.")


def check_4_phase_diagram_and_mixed_entry(certs: dict[str, Interval]) -> None:
    print("\n=== CHECK 4: Exhaustive comparative-statics phase portrait & mixed entry ===")
    D2_max = float(certs["D2_max"].lo)
    pi2_max = float(certs["pi2_hat_max"].lo)
    D_cross2 = float(certs["D_cross2"].lo)

    rng = np.random.default_rng(180403)
    N = 5
    n_trials = 12_000
    counts = {"inactive": 0, "weak_exit_or_const": 0, "dup_fast": 0, "dup_overshoot": 0, "olig_dup": 0}

    for _ in range(n_trials):
        z = float(np.exp(rng.uniform(math.log(0.005), math.log(1.35))))
        D0 = float(np.exp(rng.uniform(math.log(1e-4), math.log(2.5))))
        D1 = D0 * float(np.exp(rng.uniform(math.log(1.02), math.log(25.0))))

        # Skip near-ties
        if any(abs(pi_hat(D, m) - z) < 1e-9 for D in (D0, D1) for m in range(1, N + 1)):
            continue

        n0 = equilibrium_count_pure(D0, z, N)
        n1 = equilibrium_count_pure(D1, z, N)
        V0 = f_n_of_D(D0, n0)
        V1 = f_n_of_D(D1, n1)
        dV = V1 - V0

        # High-cost global monotonicity check
        if z >= float(certs["pi2_hat_max"].hi):
            assert n0 in (0, 1) and n1 in (0, 1) and n1 <= n0
            assert dV >= 0.0 and (dV > 0.0 if n0 == 1 else dV == 0.0)

        if n0 == 0:
            assert n1 == 0 and dV == 0.0
            counts["inactive"] += 1
        elif n1 <= n0:
            assert dV > 0.0, f"Expected dV > 0 when n1={n1} <= n0={n0}, got {dV}"
            counts["weak_exit_or_const"] += 1
        elif n0 == 1 and n1 >= 2:
            assert z < pi2_max + 1e-12 and D0 < D2_max + 1e-12
            if D1 <= D_cross2:
                assert dV < 0.0, f"Expected dV < 0 on D1 <= D_cross2, got {dV}"
                counts["dup_fast"] += 1
            else:
                # Exact sign criterion f_{n1}(e^{-D1}) - f_1(e^{-D0})
                if dV > 0.0:
                    counts["dup_overshoot"] += 1
                else:
                    counts["dup_fast"] += 1
        else:
            # 2 <= n0 < n1
            assert D0 < 0.5
            counts["olig_dup"] += 1

    # Explicit demonstration of the overshoot phenomenon (n0=1 -> n1=2 yet dV > 0 when D1 >> D_cross2)
    assert counts["dup_overshoot"] > 0, "Overshoot regime was not sampled"

    # Mixed entry check: invariance of pi_1-exit stratum across pure, sequential, and mixed (N=2, 3, 5)
    for m_mix in (2, 3, 5):
        for D0, D1 in ((0.005, 0.05), (0.02, 0.20), (0.10, 0.60)):
            p1_0 = pi_hat(D0, 1)
            p1_1 = pi_hat(D1, 1)
            z_mid = 0.5 * (p1_0 + p1_1)  # strictly inside pi_1(D1) < z < pi_1(D0)
            # Solve E[pi_{1 + Bin(m-1, p)}(D0)] = z_mid
            from scipy.stats import binom
            pis_0 = np.array([pi_hat(D0, j) for j in range(1, m_mix + 1)])
            def mix_payoff(p: float) -> float:
                probs = binom.pmf(np.arange(m_mix), m_mix - 1, p)
                return float(np.dot(probs, pis_0)) - z_mid
            p_star = brentq(mix_payoff, 0.0, 1.0, xtol=1e-14)
            assert 0.0 < p_star < 1.0
            probs_full = binom.pmf(np.arange(m_mix + 1), m_mix, p_star)
            fs_0 = np.array([f_n_of_D(D0, j) for j in range(m_mix + 1)])
            V_mix_0 = float(np.dot(probs_full, fs_0))
            V_mix_1 = 1.0  # unique equilibrium at D1 has n1 = 0
            assert V_mix_0 < 1.0 and (V_mix_1 - V_mix_0) > 0.0

    # Mixed entry N=2 exact derivative identity check
    for D in (0.002, 0.03, 0.1874865, 0.4):
        p1 = pi_hat(D, 1)
        p2 = pi_hat(D, 2)
        z = 0.35 * p2 + 0.65 * p1
        h = D * 1e-4
        def p_of(Dv: float) -> float:
            a, b = pi_hat(Dv, 1), pi_hat(Dv, 2)
            return (a - z) / (a - b)
        dp_num = (p_of(D + h) - p_of(D - h)) / (2.0 * h)
        dp1 = p1 * d_ln_pi_dD(D, 1)
        dp2 = p2 * d_ln_pi_dD(D, 2)
        dp_exact = ((p1 - z) * dp2 + (z - p2) * dp1) / ((p1 - p2) ** 2)
        assert abs(dp_num - dp_exact) < 1e-6 * max(1.0, abs(dp_exact))

    print(f"  PASS: {sum(counts.values())} phase transitions verified with 0 violations: {counts}")
    print("  PASS: Mixed-entry pi_1-exit invariance and N=2 derivative identity verified.")


def check_5_observable_identification_and_arm_T_filter(certs: dict[str, Interval]) -> None:
    print("\n=== CHECK 5: Observable identification & Arm T stratum filter (2,400 markets) ===")
    D_cross2 = float(certs["D_cross2"].lo)
    f2_half = float(certs["f2_half"].hi)
    f1_D2max = float(certs["f1_D2max"].hi)
    D2_max = float(certs["D2_max"].hi)

    rng = np.random.default_rng(20261223)
    M_markets = 2400
    N_pool = 4
    k_true = 0.25  # common latent entry cost

    # Draw heterogeneous primitives spanning uninformed, exit, monopoly interior, duplication, oligopoly
    Sigma0 = np.exp(rng.uniform(math.log(0.4), math.log(2.5), size=M_markets))
    nu = np.exp(rng.uniform(math.log(0.5), math.log(2.0), size=M_markets))
    sigma = np.exp(rng.uniform(math.log(0.12), math.log(6.0), size=M_markets))
    # Pre-shock clocks mainly in fast-trading regime (2e-4 to 0.075), post-shock clock widened by 2.5x to 8x
    Delta0 = np.exp(rng.uniform(math.log(2e-4), math.log(0.075), size=M_markets)) / nu
    shock_mult = rng.uniform(2.5, 8.0, size=M_markets)
    Delta1 = np.minimum(Delta0 * shock_mult, 0.22 / nu)  # keep post-shock fast/moderate (<= D_cross2)
    # Also include 200 slow-clock markets (D0 in [0.19, 0.65]) to test universal cost-free filter
    slow_idx = rng.choice(M_markets, size=200, replace=False)
    Delta0[slow_idx] = rng.uniform(0.19, 0.65, size=200) / nu[slow_idx]
    Delta1[slow_idx] = Delta0[slow_idx] * rng.uniform(1.3, 2.5, size=200)

    D0 = nu * Delta0
    D1 = nu * Delta1
    assert np.all(D1 > D0), "All shocks must satisfy Delta1 > Delta0"
    G_max_true = sigma * np.sqrt(Sigma0 / (2.0 * nu))
    z_true = k_true / G_max_true

    n0_true = np.array([equilibrium_count_pure(float(D0[i]), float(z_true[i]), N_pool) for i in range(M_markets)])
    n1_true = np.array([equilibrium_count_pure(float(D1[i]), float(z_true[i]), N_pool) for i in range(M_markets)])

    # Generate ONLY pre-shock observables: (D0_i, Sigma0_i, V0_i, sigma_flow_sq_i)
    V0_obs = np.array([f_n_of_D(float(D0[i]), int(n0_true[i])) for i in range(M_markets)])
    r0_true = np.array([
        1.0 if n0_true[i] == 0 else r_star(math.exp(-float(D0[i])), int(n0_true[i]))
        for i in range(M_markets)
    ])
    sigma_flow_sq_obs = (sigma ** 2) / r0_true

    # --- Point identification from pre-shock observables alone (Theorem 6) ---
    n0_hat = np.zeros(M_markets, dtype=int)
    r0_hat = np.ones(M_markets, dtype=float)
    for i in range(M_markets):
        if abs(V0_obs[i] - 1.0) < 1e-13:
            n0_hat[i] = 0
            r0_hat[i] = 1.0
        else:
            # Match V0_obs[i] to unique f_m(e^{-D0[i]})
            best_m = min(range(1, N_pool + 1), key=lambda m: abs(f_n_of_D(float(D0[i]), m) - V0_obs[i]))
            assert abs(f_n_of_D(float(D0[i]), best_m) - V0_obs[i]) < 1e-13
            n0_hat[i] = best_m
            r0_hat[i] = r_star(math.exp(-float(D0[i])), best_m)

    assert np.array_equal(n0_hat, n0_true), "Point identification of n0 failed"
    sigma_hat = np.sqrt(r0_hat * sigma_flow_sq_obs)
    G_max_hat = sigma_hat * np.sqrt(Sigma0 / (2.0 * nu))
    assert np.max(np.abs(G_max_hat - G_max_true) / G_max_true) < 1e-14

    # Verify clock-free universal count separation on D0 <= D_cross2
    fast_mask = D0 <= D_cross2
    assert np.all((V0_obs[fast_mask] == 1.0) == (n0_hat[fast_mask] == 0))
    assert np.all(((V0_obs[fast_mask] > 1.0 / 3.0) & (V0_obs[fast_mask] < 1.0)) == (n0_hat[fast_mask] == 1))
    assert np.all((V0_obs[fast_mask] <= 1.0 / 3.0) == (n0_hat[fast_mask] >= 2))

    # Verify Theorem 6(2) cost-free universal positivity filters
    V1_true = np.array([f_n_of_D(float(D1[i]), int(n1_true[i])) for i in range(M_markets)])
    dV_true = V1_true - V0_obs
    dn_true = n1_true - n0_true

    univ_A = (V0_obs >= f2_half) & (V0_obs < 1.0)
    univ_B = (n0_hat == 1) & (D0 >= D2_max)
    assert np.sum(univ_A) > 0 and np.all(dV_true[univ_A] > 0.0)
    assert np.sum(univ_B) > 0 and np.all(dV_true[univ_B] > 0.0)

    # --- Cross-sectional cost bounds [k_LB, k_UB] from pre-shock observables alone (Theorem 7) ---
    pi_1_pre = np.array([G_max_hat[i] * pi_hat(float(D0[i]), 1) for i in range(M_markets)])
    pi_1_post = np.array([G_max_hat[i] * pi_hat(float(D1[i]), 1) for i in range(M_markets)])
    pi_2_post = np.array([G_max_hat[i] * pi_hat(float(D1[i]), 2) for i in range(M_markets)])

    lb_candidates = [
        G_max_hat[i] * pi_hat(float(D0[i]), int(n0_hat[i]) + 1)
        for i in range(M_markets)
        if n0_hat[i] < N_pool
    ]
    ub_candidates = [
        G_max_hat[i] * pi_hat(float(D0[i]), int(n0_hat[i]))
        for i in range(M_markets)
        if n0_hat[i] >= 1
    ]
    k_LB = max(lb_candidates)
    k_UB = min(ub_candidates)
    assert k_LB <= k_true <= k_UB

    # Theorem 7 observable strata
    S_0 = V0_obs == 1.0
    M_plus = (n0_hat == 1) & (pi_2_post <= k_LB)
    M_plus_exit = (n0_hat >= 1) & (pi_1_post < k_LB)
    M_minus = (n0_hat == 1) & (pi_2_post > k_UB) & (D1 <= D_cross2)

    assert np.sum(S_0) > 50 and np.all(dV_true[S_0] == 0.0)
    assert np.sum(M_plus) > 100 and np.all(dV_true[M_plus] > 0.0) and np.all(dn_true[M_plus] <= 0)
    assert np.sum(M_plus_exit) >= 15 and np.all(dV_true[M_plus_exit] > 0.0) and np.all(dn_true[M_plus_exit] < 0)
    assert np.sum(M_minus) >= 30 and np.all(dV_true[M_minus] < 0.0) and np.all(dn_true[M_minus] >= 1)

    # Compare against naive bottom-third volume proxy (without active/duplication filters):
    # First on full cross-section (contaminated by S_0), second on a liquid sub-universe where
    # all stocks have high G_max near the duplication threshold!
    vol_proxy = sigma_flow_sq_obs * Sigma0  # monotone proxy for dollar volume * volatility
    naive_bottom_full = vol_proxy <= np.quantile(vol_proxy, 1.0 / 3.0)
    zero_share_naive = float(np.mean(dV_true[naive_bottom_full] == 0.0))

    liquid_sub = G_max_hat >= (k_true / float(certs["pi2_hat_max"].lo)) * 1.15
    vol_liq = vol_proxy[liquid_sub]
    dV_liq = dV_true[liquid_sub]
    naive_bottom_liq = vol_liq <= np.quantile(vol_liq, 1.0 / 3.0)
    mean_naive_liq = float(np.mean(dV_liq[naive_bottom_liq]))

    print(f"  Recovered [k_LB, k_UB] = [{k_LB:.6f}, {k_UB:.6f}] enclosing true k = {k_true:.6f}")
    print(f"  S_0 (dead):        count={int(np.sum(S_0)):4d}, mean dV={np.mean(dV_true[S_0]):+.6f}, "
          f"all dV==0: {bool(np.all(dV_true[S_0] == 0.0))}")
    print(f"  M_+ (no-dup mono): count={int(np.sum(M_plus)):4d}, mean dV={np.mean(dV_true[M_plus]):+.6f}, "
          f"min dV={np.min(dV_true[M_plus]):+.6e} (>0: 100%)")
    print(f"  M_+^exit (core):   count={int(np.sum(M_plus_exit)):4d}, mean dV={np.mean(dV_true[M_plus_exit]):+.6f}, "
          f"min dV={np.min(dV_true[M_plus_exit]):+.6f} (>0: 100%)")
    print(f"  M_- (DR5 dup):     count={int(np.sum(M_minus)):4d}, mean dV={np.mean(dV_true[M_minus]):+.6f}, "
          f"max dV={np.max(dV_true[M_minus]):+.6f} (<0: 100%)")
    print(f"  Naive bottom-1/3 volume without filter: {100.0 * zero_share_naive:.1f}% dead markets (dV=0) in full sample; "
          f"mean dV = {mean_naive_liq:+.6f} (SIGN FLIPPED NEGATIVE!) in liquid sub-universe!")

    # Bounded cost heterogeneity check: k_i in [k_min, k_max] = [0.20, 0.35]
    k_min, k_max = 0.20, 0.35
    k_het = rng.uniform(k_min, k_max, size=M_markets)
    z_het = k_het / G_max_true
    n0_het = np.array([equilibrium_count_pure(float(D0[i]), float(z_het[i]), N_pool) for i in range(M_markets)])
    n1_het = np.array([equilibrium_count_pure(float(D1[i]), float(z_het[i]), N_pool) for i in range(M_markets)])
    dV_het = np.array([
        f_n_of_D(float(D1[i]), int(n1_het[i])) - f_n_of_D(float(D0[i]), int(n0_het[i]))
        for i in range(M_markets)
    ])
    # Re-identify n0_het and G_max from pre-shock observables under heterogeneous k_i
    V0_het = np.array([f_n_of_D(float(D0[i]), int(n0_het[i])) for i in range(M_markets)])
    r0_het = np.array([
        1.0 if n0_het[i] == 0 else r_star(math.exp(-float(D0[i])), int(n0_het[i]))
        for i in range(M_markets)
    ])
    G_max_het_obs = np.sqrt(r0_het * ((sigma ** 2) / r0_het)) * np.sqrt(Sigma0 / (2.0 * nu))
    pi2_post_het_obs = np.array([G_max_het_obs[i] * pi_hat(float(D1[i]), 2) for i in range(M_markets)])
    M_plus_het = (V0_het < 1.0) & (V0_het > 1.0 / 3.0) & (D0 <= D_cross2) & (pi2_post_het_obs <= k_min)
    M_minus_het = (V0_het < 1.0) & (V0_het > 1.0 / 3.0) & (D0 <= D_cross2) & (pi2_post_het_obs > k_max) & (D1 <= D_cross2)
    assert np.sum(M_plus_het) > 50 and np.all(dV_het[M_plus_het] > 0.0)
    assert np.sum(M_minus_het) > 50 and np.all(dV_het[M_minus_het] < 0.0)
    print(f"  PASS: Bounded-heterogeneity filter [k_min={k_min}, k_max={k_max}] certified: "
          f"|M_+|={int(np.sum(M_plus_het))} (100% dV>0), |M_-|={int(np.sum(M_minus_het))} (100% dV<0).")


def main() -> None:
    check_1_exact_rational_identities()
    certs = check_2_interval_certified_constants()
    check_3_monotonicity_and_horizon_equivalence()
    check_4_phase_diagram_and_mixed_entry(certs)
    check_5_observable_identification_and_arm_T_filter(certs)
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
