#!/usr/bin/env python3
"""The sixteen-interval bisection of pi_1/pi_2 (Section "Analytic boundary cases", label sec:law3-boundary,
proof of the proposition on the unanticipated second entrant), and the crossing that rests on it.

Claims of the text that are tested here:
  A  on each [u,v] = [j/16,(j+1)/16], j = 0..15, with a <= sqrt(r_1(u)) and b >= sqrt(r_2(v)) from 24 bisections of
     [7/10,1] and [1/2,3/4],
        a/(1-ua) - b/(1-vb) (1 + 2b^4(1+b^2)/(3+2b^2-9b^4)) > 3/100;
     hence pi_1/pi_2 increases strictly in q on (0,1).
  B  pi_dev/pi_2 tends to 3/(4 sqrt 2) < 1 as q -> 0, exceeds 1 near q = 1, and equals 1 at one point only, with
     nu Delta* = 0.3383704133761107 to 16 decimals. (The text prints this number with dots behind it. The digits
     are 0.33837041337611069179..., so the printed last digit is rounded, and the dots do not continue it.)
  C  the printed values of pi_dev/pi_1 and pi_dev/pi_2 for one incumbent.

A is done twice: exactly as printed, in rational arithmetic without any rounding, and on 256 intervals in ball
arithmetic (python-flint, outward rounding) with roots enclosed by another method. B and C are done in ball arithmetic.
Taken from the text and not proved here: the root lemma, the formula for the logarithmic derivative of Theta_n/q,
and the formula for pi_dev/pi_1.

Exit code 0 only if every line is PASS.   Run: python3 -B ratio_bisection.py
"""
import sys
from fractions import Fraction as Q
from flint import arb, fmpq, ctx

ctx.prec = 256
FAILED = []


def check(name, ok, info=''):
    ok = ok is True
    print('%s  %s%s' % ('PASS' if ok else 'FAIL', name, '  ' + info if info else ''))
    if not ok:
        FAILED.append(name)


def ball(x):
    return arb(fmpq(x.numerator, x.denominator))


# ---------------------------------------------------------------- A, as printed, exact
def side(n, x, q):
    """(n+1)x^2-1 < q x^3 (1+(n-1)x^2): the midpoint is below the root."""
    return (n + 1) * x * x - 1 < q * x**3 * (1 + (n - 1) * x * x)


def bisect(n, q, lo, hi, steps=24):
    if not side(n, lo, q) or side(n, hi, q):
        return None
    for _ in range(steps):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if side(n, m, q) else (lo, m)
    return lo, hi


def printed_bound(u, v, a, b):
    return a / (1 - u * a) - b / (1 - v * b) * (1 + 2 * b**4 * (1 + b * b) / (3 + 2 * b * b - 9 * b**4))


def part_a():
    print('A. The printed bisection, in exact rational arithmetic')
    # g_n increases where Q_n(r) = -3(n^2-1)r^2+(4n-6)r+3 > 0. Q_1 = 3-2r > 0 on (0,1]; Q_2 is concave, so two ends suffice.
    q2 = lambda r: 3 + 2 * r - 9 * r * r
    check('start brackets lie on the increasing branches', 3 - 2 * Q(1) > 0 and q2(Q(1, 4)) > 0 and q2(Q(9, 16)) > 0)
    check('Q_2 decreases for r >= 1/4', 2 - 18 * Q(1, 4) < 0)
    least = None
    for j in range(16):
        u, v = Q(j, 16), Q(j + 1, 16)
        ra, rb = bisect(1, u, Q(7, 10), Q(1)), bisect(2, v, Q(1, 2), Q(3, 4))
        if ra is None or rb is None:
            check('interval %2d' % j, False, 'the start bracket holds no root')
            continue
        a, b = ra[0], rb[1]
        ok = 1 - u * a > 0 and 1 - v * b > 0 and q2(b * b) > 0
        x = printed_bound(u, v, a, b)
        least = x if least is None else min(least, x)
        check('interval %2d  [%2d/16,%2d/16]  bound > 3/100' % (j, j, j + 1), ok and x > Q(3, 100), 'bound %.9f' % float(x))
    print('      smallest of the sixteen bounds: %.9f' % float(least))


# ---------------------------------------------------------------- ball arithmetic
def root(n, q):
    """Ball that holds r_n(q), 0 < q < 1, for an exact or tight ball q: the sign of q - g_n(r) is decided at both ends."""
    F = lambda r: ((n + 1) * r - 1) - q * r * r.sqrt() * (1 + (n - 1) * r)
    lo, hi = arb(1) / (n + 1), arb(1) if n == 1 else arb(5) / 9
    if n > 2 or not F(hi) > 0:
        raise ArithmeticError('no bracket')
    lo, hi = lo.mid(), hi.mid()
    if not F(lo) < 0:
        lo = (lo - arb(2)**-200).mid()
    while hi - lo > arb(2)**-180:
        m = ((lo + hi) / 2).mid()
        s = F(m)
        if s > 0:
            hi = m
        elif s < 0:
            lo = m
        else:
            break
    return lo.union(hi)


def log_slope(n, r, q):
    s = r.sqrt()
    return s / (1 - q * s) * (1 + 2 * (n - 1) * r * r * (1 + (n - 1) * r) / (-3 * (n * n - 1) * r * r + (4 * n - 6) * r + 3))


def theta(r, q):
    return q * (r * (1 - r)).sqrt() / (1 - q * r.sqrt())


def ratio12(q):
    return 2 * theta(root(1, q), q) / theta(root(2, q), q)


def dev1(q):
    r = root(1, q)
    return r / (1 + (2 * (1 - r)).sqrt())


def part_a2():
    print('A2. The same fact on 256 intervals, in ball arithmetic')
    K, least = 256, None
    ok = True
    for j in range(K):
        u, v = arb(j) / K, arb(j + 1) / K
        r1 = arb(1) / 2 if j == 0 else root(1, u)
        # r_2(1) is the root of g_2 = 1; root() accepts q = 1 for n = 2
        r2 = root(2, v)
        x = log_slope(1, r1, u) - log_slope(2, r2, v)
        ok = ok and bool(x > arb(3) / 100)
        least = x.lower() if least is None else min(least, x.lower(), key=float)
    check('d/dq ln(pi_1/pi_2) > 3/100 on all 256 intervals', ok, 'smallest lower bound %.9f' % float(least))
    nodes = [ratio12(arb(k) / 64) for k in range(1, 64)]
    check('pi_1/pi_2 increases along q = 1/64,...,63/64 (no derivative used)', all(bool(x < y) for x, y in zip(nodes, nodes[1:])))


# ---------------------------------------------------------------- B
def part_b():
    print('B. The crossing of pi_dev and pi_2')
    r1, r2 = arb(1) / 2, arb(1) / 3          # q = 0
    lim = r1 / (1 + (2 * (1 - r1)).sqrt()) * 2 * (r1 * (1 - r1)).sqrt() / (r2 * (1 - r2)).sqrt()
    c = 3 / (4 * arb(2).sqrt())
    check('limit at q -> 0 is 3/(4 sqrt 2) and is < 1', lim.overlaps(c) and lim.rad() < arb(2)**-200 and bool(lim < 1), str(lim.str(15)))
    f = lambda D: dev1((-D).exp()) * ratio12((-D).exp())
    check('pi_dev/pi_2 > 1 at nu Delta = 1/64', bool(f(arb(1) / 64) > 1), f(arb(1) / 64).str(12))
    lo, hi = arb(33837041337611065) / 10**17, arb(33837041337611075) / 10**17
    check('pi_dev/pi_2 > 1 at nu Delta = 0.33837041337611065', bool(f(lo) > 1), (f(lo) - 1).str(6))
    check('pi_dev/pi_2 < 1 at nu Delta = 0.33837041337611075', bool(f(hi) < 1), (f(hi) - 1).str(6))
    print('      so nu Delta* rounds to the printed 0.3383704133761107')
    lo, hi = lo.mid(), hi.mid()
    if not (f(lo) > 1 and f(hi) < 1):
        raise ArithmeticError('no crossing')
    while hi - lo > arb(2)**-120:
        m = ((lo + hi) / 2).mid()
        s = f(m) - 1
        if s > 0:
            lo = m
        elif s < 0:
            hi = m
        else:
            break
    x = lo.union(hi)
    print('NOTE  nu Delta* = %s' % x.str(30))
    check('its digits begin 0.33837041337611069', bool(x > arb('0.33837041337611069')) and bool(x < arb('0.33837041337611070')))
    print('      One crossing only: r/(1+sqrt(2(1-r))) increases in r, r_1 increases in q, and pi_1/pi_2 increases by A.')


# ---------------------------------------------------------------- C
def part_c():
    print('C. Printed values for one incumbent')
    half = lambda d: arb(1) / (2 * 10**d)
    for k, p in ((2, '0.445'), (4, '0.627'), (6, '0.782'), (10, '0.939'), (16, '0.992'), (20, '0.998')):
        x = dev1((-arb(2)**-k).exp())
        check('pi_dev/pi_1 at Delta = 2^-%d rounds to %s' % (k, p), bool(abs(x - arb(p)) < half(3)), x.str(9))
    q8, q64 = (-arb(1) / 8).exp(), (-arb(1) / 64).exp()
    for name, x, p in (('pi_dev/pi_1 at D = 1/8 ', dev1(q8), '0.535575'), ('pi_dev/pi_2 at D = 1/8 ', dev1(q8) * ratio12(q8), '1.609181'),
                       ('pi_dev/pi_2 at D = 1/64', dev1(q64) * ratio12(q64), '5.088925')):
        check('%s rounds to %s' % (name, p), bool(abs(x - arb(p)) < half(6)), x.str(12))


if __name__ == '__main__':
    for part in (part_a, part_a2, part_b, part_c):
        part()
    print('ALL PASS' if not FAILED else 'FAILED: %d' % len(FAILED))
    sys.exit(1 if FAILED else 0)
