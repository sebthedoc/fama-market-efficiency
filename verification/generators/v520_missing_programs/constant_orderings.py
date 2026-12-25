#!/usr/bin/env python3
"""The threshold constants of Remark 2.113 (label cs:rem:constants), in ball arithmetic (python-flint, outward rounding).

Claims of the text that are tested here:
  A  the six enclosures of equation cs:eq:enclosures
  B  six strict orderings:  0 < D_2max,  D_2max < D_cross,  D_cross < D_rate,  D_rate < 1/2,
                            f_2(D_2max) < 1/3 (with gap > 0.057565),  f_1(D_2max) < f_2(1/2)
  C  the closed form D_rate = ln(1+sqrt 2)/2 = 0.4406867935097715..., with r_2 = sqrt 2 - 1

Method. The text (and the older program) work with x = 1/r. Here the variable is r itself: for a dyadic r the
interval D = -ln g_n(r) is evaluated directly, and r is bisected. D_2max is enclosed twice: by the sign of the derivative of
ln pi_2, and without any derivative, by three values of pi_2 whose middle one is the largest. The second needs only that
pi_2 has one peak (Theorem cs:thm:rent-shape). Taken from the text and not proved here: that theorem, the
monotonicity of f_n (Lemma cs:lem:fn-mono) and of r_n(q).

Exit code 0 only if every line is PASS.   Run: python3 -B constant_orderings.py
"""
import sys
from flint import arb, ctx

ctx.prec = 400
FAILED = []
TOL = arb(2)**-300


def check(name, ok, info=''):
    ok = ok is True
    print('%s  %s%s' % ('PASS' if ok else 'FAIL', name, '  ' + info if info else ''))
    if not ok:
        FAILED.append(name)


def g(n, r):
    return ((n + 1) * r - 1) / (r * r.sqrt() * (1 + (n - 1) * r))


def D_of(n, r):
    return -g(n, r).log()


def f_of(n, r):
    q = g(n, r)
    return (1 - q) / (1 - q * r)


def pi_of(n, r):
    q = g(n, r)
    return (2 * D_of(n, r)).sqrt() / n * q * (r * (1 - r)).sqrt() / (1 - q * r.sqrt())


def bracket(F, lo, hi, tol=TOL):
    """Dyadic lo < hi with F(lo) < 0 < F(hi), both signs decided, hi-lo <= tol or as small as the precision allows."""
    if not (F(lo) < 0 and F(hi) > 0):
        raise ArithmeticError('no sign change at the start')
    while hi - lo > tol:
        m = ((lo + hi) / 2).mid()
        s = F(m)
        if s < 0:
            lo = m
        elif s > 0:
            hi = m
        else:
            break
    return lo, hi


def slope2(r):
    """d/dD ln pi_2 at r = r_2(e^-D): 1/(2D) - 1 - q Psi_2(q)."""
    q, s = g(2, r), r.sqrt()
    psi = s / (1 - q * s) * (1 + 2 * r * r * (1 + r) / (3 + 2 * r - 9 * r * r))
    return 1 / (2 * D_of(2, r)) - 1 - q * psi


def within(x, lo, hi):
    return bool(x > arb(lo)) and bool(x < arb(hi))


def main():
    # On the increasing branch r falls as D rises. r_2 runs over (1/3, rbar_2), 0.53 < rbar_2 < 5/9.
    lo, hi = arb('0.35').mid(), arb('0.53').mid()
    check('g_2 increases on [1/3, 5/9]: Q_2 > 0 at both ends and concave', bool(3 + 2 * arb(1) / 3 - arb(1) > 0) and bool(3 + arb(10) / 9 - arb(25) / 9 > 0))
    check('0 < g_2 < 1 at both ends of [0.35, 0.53]', all(bool(g(2, x) > 0) and bool(g(2, x) < 1) for x in (lo, hi)))
    r1_at = lambda D: arb.union(*bracket(lambda r: D - D_of(1, r), arb('0.51').mid(), arb('0.9999').mid()))
    r2_at = lambda D: arb.union(*bracket(lambda r: D - D_of(2, r), lo, hi))

    a, b = bracket(slope2, lo, hi)
    rm = a.union(b)
    Dm = D_of(2, a).union(D_of(2, b))
    pm = pi_of(2, rm)
    f2m, f1m = f_of(2, rm), f_of(1, r1_at(Dm))
    c, d = bracket(lambda r: arb(1) / 3 - f_of(2, r), lo, hi)
    Dc = D_of(2, c.union(d))
    f2h = f_of(2, r2_at(arb(1) / 2))

    print('A. The six enclosures')
    for name, x, l, h in (('D_2max        ', Dm, '0.187486498195', '0.187486498196'), ('pi_2max       ', pm, '0.288313650418', '0.288313650420'),
                          ('f_2 at D_2max ', f2m, '0.275767560949', '0.275767560951'), ('f_1 at D_2max ', f1m, '0.498298027476', '0.498298027478'),
                          ('D_cross       ', Dc, '0.244703538988', '0.244703538989'), ('f_2 at D = 1/2', f2h, '0.522558449889', '0.522558449891')):
        check('%s in [%s, %s]' % (name, l, h), within(x, l, h), x.str(30))
    e = arb(2)**-60
    rl, rh, r0 = (rm - e).mid(), (rm + e).mid(), rm.mid()
    check('D_2max again without a derivative: pi_2 at a middle point exceeds pi_2 on both sides',
          bool(pi_of(2, r0) > pi_of(2, rl)) and bool(pi_of(2, r0) > pi_of(2, rh)))
    Dw = D_of(2, rl).union(D_of(2, rh))
    check('   so the peak lies in the printed interval', within(Dw, '0.187486498195', '0.187486498196'), Dw.str(20))
    pw = pi_of(2, rl.union(rh))
    check('   and its height too', within(pw, '0.288313650418', '0.288313650420'), pw.str(20))

    print('B. The six orderings')
    rs = arb(2).sqrt() - 1
    Dr = (1 + arb(2).sqrt()).log() / 2
    check('0 < D_2max', bool(Dm > 0), Dm.str(12))
    check('D_2max < D_cross', bool(Dm < Dc), 'gap ' + (Dc - Dm).str(12))
    check('D_cross < D_rate', bool(Dc < Dr), 'gap ' + (Dr - Dc).str(12))
    check('D_rate < 1/2', bool(Dr < arb(1) / 2), 'gap ' + (arb(1) / 2 - Dr).str(12))
    gap = arb(1) / 3 - f2m
    check('f_2(D_2max) < 1/3, gap > 0.057565', bool(gap > arb('0.057565')), 'gap ' + gap.str(12))
    check('f_1(D_2max) < f_2(1/2)', bool(f1m < f2h), 'gap ' + (f2h - f1m).str(12))

    print('C. The closed form of D_rate')
    u, v = bracket(lambda r: -2 * D_of(2, r) - r.log(), lo, hi)
    check('root of -ln r_2 = 2D found by bisection is sqrt 2 - 1', u.union(v).overlaps(rs) and bool(v - u < arb(2)**-290), u.union(v).str(25))
    check('D there is ln(1+sqrt 2)/2', D_of(2, rs).overlaps(Dr) and D_of(2, rs).rad() < arb(2)**-300)
    check('digits 0.4406867935097715...', within(Dr, '0.4406867935097715', '0.4406867935097716'), Dr.str(25))
    print('ALL PASS' if not FAILED else 'FAILED: %d' % len(FAILED))
    return 1 if FAILED else 0


if __name__ == '__main__':
    sys.exit(main())
