"""Exact certificates for the one-step inequalities of the uniqueness module (label prefix uq).
Part A (two insiders): polynomial inequalities on the triangle n>=0, r>=0, 4n+6r<=3, proved by
  nonnegative Bernstein coefficients in exact rational arithmetic, with exact subdivision.
Part B (three insiders): a two-variable inequality proved by ball arithmetic (python-flint, outward
  rounding) and bisection of the parameter box.
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys, time
from fractions import Fraction as Fr
from math import comb
import sympy as sp
from flint import arb, ctx

n, r = sp.symbols('n r')
half = sp.Rational(1, 2)
fails = 0

def report(name, ok, extra=''):
    global fails
    fails += (not ok)
    print(('PASS ' if ok else 'FAIL ') + name + (' | ' + extra if extra else ''), flush=True)

def bern_triangle(poly):
    """Bernstein coefficients on the triangle (0,0),(3/4,0),(0,1/2)."""
    a, b = sp.symbols('a b')
    p = sp.Poly(sp.expand(poly.subs({n: sp.Rational(3, 4)*a, r: half*b}, simultaneous=True)), a, b)
    d = p.total_degree()
    c = {m: Fr(int(v.p), int(v.q)) for m, v in p.terms()}
    B = {}
    for i in range(d+1):
        for j in range(d+1-i):
            s = Fr(0)
            for (k, l), v in c.items():
                if k <= i and l <= j:
                    s += v*Fr(comb(i, k)*comb(j, l), comb(d, k)*comb(d-k, l))
            B[(i, j)] = s
    return d, B

def split(d, B):
    """Uniform split into four triangles; each control net is computed from the blossom."""
    V = [(Fr(1), Fr(0), Fr(0)), (Fr(0), Fr(1), Fr(0)), (Fr(0), Fr(0), Fr(1))]
    mid = lambda p, q: tuple((x+y)/2 for x, y in zip(p, q))
    m01, m12, m02 = mid(V[0], V[1]), mid(V[1], V[2]), mid(V[0], V[2])
    return [blossom_tri(d, B, T) for T in ((V[0], m01, m02), (m01, V[1], m12), (m02, m12, V[2]), (m01, m12, m02))]

def step(B, k, u):
    """One de Casteljau step from degree k to k-1 at barycentric point u; index (i,j), third = k-i-j.
    Barycentric order (w0,w1,w2) with w1 ~ i, w2 ~ j, w0 ~ rest."""
    return {(i, j): u[0]*B[(i, j)]+u[1]*B[(i+1, j)]+u[2]*B[(i, j+1)] for i in range(k) for j in range(k-i)}

def blossom_tri(d, B, T):
    out = {}
    lay1 = [B]
    for a in range(d):
        lay1.append(step(lay1[-1], d-a, T[1]))
    for i in range(d+1):
        cur = lay1[i]
        for j in range(d+1-i):
            c = cur
            for a in range(d-i-j):
                c = step(c, d-i-j-a, T[0])
            out[(i, j)] = c[(0, 0)]
            if j < d-i:
                cur = step(cur, d-i-j, T[2])
    return out

def certify(name, poly, depth=5):
    d, B = bern_triangle(poly)
    todo, count, level = [B], 0, 0
    while todo and level <= depth:
        nxt = []
        for b in todo:
            if min(b.values()) >= 0:
                count += 1
            else:
                nxt += split(d, b)
        todo, level = nxt, level+1
    report(name, not todo, 'degree %d, %d triangles, open %d' % (d, count, len(todo)))

def selftest():
    # the control nets after a split reproduce the polynomial at the centroid of each piece
    p = n**3*r-2*n*r**2+n-r+sp.Rational(1, 7)
    d, B = bern_triangle(p)
    V = [(0, 0), (Fr(3, 4), 0), (0, Fr(1, 2))]
    mid = lambda a, b: ((a[0]+b[0])/Fr(2), (a[1]+b[1])/Fr(2))
    m01, m12, m02 = mid(V[0], V[1]), mid(V[1], V[2]), mid(V[0], V[2])
    ok = True
    for T, C in zip([(V[0], m01, m02), (m01, V[1], m12), (m02, m12, V[2]), (m01, m12, m02)], split(d, B)):
        c, w = C, (Fr(1, 3),)*3
        for k in range(d, 0, -1): c = step(c, k, w)
        x, z = sum(v[0] for v in T)/Fr(3), sum(v[1] for v in T)/Fr(3)
        ok &= (c[(0, 0)] == x**3*z-2*x*z**2+x-z+Fr(1, 7))
    report('A0: self-test of the Bernstein routines', ok)

def part_A():
    selftest()
    kap = sp.Rational(3, 4)-sp.Rational(3, 2)*r-n            # kappa on the triangle
    nh = n*(1-n*kap)                                          # upper bound for n'
    psi = 1-n/2-r
    # (A1) n' <= nh
    A1 = sp.cancel((nh*(1+nh)**2*((1+n)*(1-n/2)-n*r)**2-n*(1+n)*(1+nh/2)**2)/n**2)
    num, den = sp.fraction(sp.together(A1)); assert den.is_number and den > 0
    certify('A1: n(t+1) <= n(1-n kappa)', num)
    R, Rm = r/psi, r/(1-r)
    p0, q0 = (1+n)/(2*psi), 2-(1+n)/(2+n)
    e = 1/(2*n)
    P, Q = e+R*(1+e)+p0, e+Rm*(1+e)+q0
    J, M = p0+(R-1)*q0, P-half+R/2
    assert sp.simplify(P*(1-Rm)-Q*(1-R)-J) == 0
    h = n*(n+r)/((1-r)*(2+n))
    th = (1+nh/2)/(1+n)
    rb = th*r/(psi+th*r)
    kl = sp.Rational(3, 4)-sp.Rational(3, 2)*rb-nh
    def go(name, ex):
        num, den = sp.fraction(sp.cancel(sp.together(ex)))
        # sign of the denominator: it is certified positive as well
        s = 1 if den.subs({n: sp.Rational(1, 10), r: sp.Rational(1, 10)}) > 0 else -1
        # remove the factor n^k of the denominator before certifying it
        den = sp.factor(s*den); num = sp.expand(s*num)
        while sp.rem(sp.expand(den), n, n) == 0:
            den = sp.cancel(den/n)
        certify(name+' (numerator)', num); certify(name+' (denominator)', sp.expand(den))
    go('A2: cone inequality', (1-h)*(kl*Q+J/2)-kap*(M+kl))
    go('A3: (1-h)Q-kappa', (1-h)*Q-kap)
    go('A4: M+kappa_low', M+kl)
    certify('A5: psi-r/(1+n), numerator', sp.expand((1+n)*psi-r))
    certify('A6: 2-n^2-3r-2rn', 2-n**2-3*r-2*r*n)

def part_B():
    ctx.prec = 80
    def G(x): return 1-x/3-(1+x)*(3+x)/(3*(5+x))
    def I(x, m, Gx): return G(m)/(2-G(m))-(1+m/3)/(1+x)*Gx/(2-2*x/3-Gx)
    def II(x, m, Gx): return m*(1+m)**2-x*(1+m/3)**2*(1-G(m)/2)**2/((1+x)*(1-x/3-Gx/2)**2)
    def ball(lo, hi):
        lo, hi = arb(lo.numerator)/lo.denominator, arb(hi.numerator)/hi.denominator
        return lo.union(hi)
    def cover(test, box, depth=26):
        st, cnt = [(box, 0)], 0
        while st:
            (a, b, c, d), k = st.pop()
            if test(ball(a, b), ball(c, d)): cnt += 1; continue
            if k >= depth: return None
            if (b-a) >= (d-c): m = (a+b)/2; st += [((a, m, c, d), k+1), ((m, b, c, d), k+1)]
            else: m = (c+d)/2; st += [((a, b, c, m), k+1), ((a, b, m, d), k+1)]
        return cnt
    box = (Fr(46, 100), Fr(13723, 10000), Fr(0), Fr(1))
    def t1(x, s):
        m, Gx = x*s, G(x); return bool(I(x, m, Gx) > 0) or bool(II(x, m, Gx) > 0)
    c = cover(t1, box); report('B1: (I) and (II) exclude each other, N=3', c is not None, '%s boxes' % c)
    # n' < n at r = G(n)/2 and positivity of psi - phi r and of the denominators
    def t2(x, s):
        g = G(x)/2; psi = 1-x/3-g
        return bool((psi+g/(1+x))*(1+x).sqrt()-(1+x/3)/(1+x) > 0) and bool(psi-g/(1+x) > 0)
    c = cover(t2, box); report('B2: n(t+1) < n(t) at the edge, N=3', c is not None, '%s boxes' % c)
    x = arb(13723)/10000
    report('B3: G(1.3723) < 0 for N=3', bool(x*x+3*x-6 > 0))

t0 = time.time()
w = sys.argv[1] if len(sys.argv) > 1 else 'AB'
if 'A' in w: part_A()
if 'B' in w: part_B()
print('failures:', fails, '| seconds: %.0f' % (time.time()-t0))
sys.exit(fails > 0)
