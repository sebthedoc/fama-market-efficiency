#!/usr/bin/env python3
"""Certificate "a word with a run of length 26" (label cb:cert:witness, Appendix 4E), by a program of its own.

Claims:
  A  for N = 81 and w = (+^26,-,+^26,-,+^26): J = 75, S_1 has exactly 6 roots in the open unit disc and none on the circle, so U = 74
  B  U = J for each of the 26 words +^a and the 676 words (+^a,-,+^b), 1 <= a,b <= 26
Besides, not claimed by the certificate but by the theorem that rests on it:
  C  U = J for all words with N <= 9 (510 words)

Method. The text counts with the Schur-Cohn recursion. Here all roots of S_1 are enclosed one by one: from
approximations z_1..z_d, the discs |z - z_k| <= d |S_1(z_k)| / (|lead| prod_{j != k} |z_k - z_j|) hold all roots, and a disc that
meets no other holds exactly one (Smith 1970, from Gershgorin's theorem). Radii are computed in ball arithmetic
(python-flint, outward rounding) from ball coefficients, so they hold for the true S_1. Each disc must lie strictly
inside or strictly outside the unit circle.

Exit code 0 only if every line is PASS.   Run: python3 -B count_witness_roots.py
"""
import sys
from itertools import product
from flint import arb, acb, arb_poly, acb_poly, ctx

FAILED = []


def check(name, ok, info=''):
    ok = ok is True
    print('%s  %s%s' % ('PASS' if ok else 'FAIL', name, '  ' + info if info else ''), flush=True)
    if not ok:
        FAILED.append(name)


def root(u, sign):
    """Ball for the root of 8(1-2u)t^2(1-t) = 1-2t with this sign (t < 1/2), for every u of the ball."""
    F = lambda t: 8 * (1 - 2 * u) * t * t * (1 - t) - (1 - 2 * t)
    lo, hi = (arb(0), arb(1) / 2) if sign > 0 else (arb(-8), arb(0))     # F < 0 at 0; F > 0 at 1/2 and at -8
    if not (F(arb(0)) < 0 and F(hi if sign > 0 else lo) > 0):
        raise ArithmeticError('no bracket')
    while True:
        m = ((lo + hi) / 2).mid()
        s = F(m)
        if s < 0:
            lo, hi = (m, hi) if sign > 0 else (lo, m)
        elif s > 0:
            hi, lo = (m, lo) if sign > 0 else (hi, m)
        else:
            return lo.union(hi)
        if hi - lo < arb(2)**(20 - ctx.prec):
            return lo.union(hi)


def s1(word):
    """S_1 as a polynomial with ball coefficients; word = (s_1, ..., s_(N-1))."""
    S, X, u = arb_poly([1]), arb_poly([arb(1) / 2]), arb(0)
    for s in reversed(word):
        u = root(u, s)
        y = (1 - 2 * u) / (2 * (1 - u))
        c, l = (1 - 2 * y) * (1 - y), arb_poly([1 - 2 * y, y])
        S, X = l * S - X * (2 * y * c), l * (S * y + X * c)
    return S


def count(p):
    """(roots inside, roots outside) of the unit circle, or None if not decided."""
    d = p.degree()
    q = acb_poly([acb(x.mid()) for x in p.coeffs()])
    z = [acb(x.real.mid(), x.imag.mid()) for x in q.roots()] if d > 0 else []
    if len(z) != d or not abs(p[d]) > 0:
        return None
    pc, lead, rad = acb_poly(p), abs(p[d]), []
    for k in range(d):
        prod = lead
        for j in range(d):
            if j != k:
                prod = prod * abs(z[k] - z[j])
        rad.append((d * abs(pc(z[k])) / prod).upper())
    if any(not abs(z[k] - z[j]) > rad[k] + rad[j] for k in range(d) for j in range(k)):
        return None
    inside = sum(bool(abs(z[k]) + rad[k] < 1) for k in range(d))
    outside = sum(bool(abs(z[k]) - rad[k] > 1) for k in range(d))
    return (inside, outside) if inside + outside == d else None


def pairs(w):
    return sum(a == b == 1 for a, b in zip(w, w[1:]))


def main():
    ctx.prec = 500
    run = lambda *r: tuple(x for i, k in enumerate(r) for x in ([-1] if i else []) + [1] * k)
    w = run(26, 26, 26)
    p = s1(w)
    c = count(p)
    print('A. The word of N = 81')
    check('N = 81, degree 80, J = 75', len(w) == 80 and p.degree() == 80 and pairs(w) == 75)
    check('6 roots inside, 74 outside, none on the circle', c == (6, 74), str(c))
    ctx.prec = 300
    print('B. Words with one and with two runs')
    bad = [a for a in range(1, 27) if (lambda x: count(s1(x)) != (len(x) - pairs(x), pairs(x)))(run(a))]
    check('U = J for the 26 words +^a', not bad, str(bad or ''))
    bad = [(a, b) for a in range(1, 27) for b in range(1, 27)
           if (lambda x: count(s1(x)) != (len(x) - pairs(x), pairs(x)))(run(a, b))]
    check('U = J for the 676 words (+^a,-,+^b)', not bad, str(bad or ''))
    print('C. All short words')
    words = [x for n in range(1, 9) for x in product((1, -1), repeat=n)]
    bad = [x for x in words if count(s1(x)) != (len(x) - pairs(x), pairs(x))]
    check('U = J for all %d words with 2 <= N <= 9' % len(words), not bad, str(bad or ''))
    print('ALL PASS' if not FAILED else 'FAILED: %d' % len(FAILED))
    return 1 if FAILED else 0


if __name__ == '__main__':
    sys.exit(main())
