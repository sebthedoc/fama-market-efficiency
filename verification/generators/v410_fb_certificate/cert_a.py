"""Certificate A: existence of the free-boundary solution (ball arithmetic, Arb via python-flint).

Unknowns theta = (Gamma, D0 = Delta(1), s = sqrt(1-p*)).  Interval Newton (Krawczyk) on
F1 = 2m s^2 - kappa - s h w,  F2 = s h - Gamma/m - (1-2s^2) Y(s),  F3 = Y_I(q=0),
where (h, Delta, w) solves the regular-singular system in r = sqrt(1-p) on [0,s] and
Y_I solves dY/dq = -a/(2(Gamma/m + qY)), q = 2p-1.

usage: python cert_a.py KAPPA_SQUARED_NUM KAPPA_SQUARED_DEN Gamma0 Delta0 pstar0
"""
import sys, time
import flint
from flint import arb, fmpq

flint.ctx.prec = 200
T0 = time.time()
N = 40              # degree of the expansion at r = 0
R0 = fmpq(1, 8)     # end of the expansion
K = 28              # Taylor order of the integrator
HMAX = fmpq(1, 64)


def say(*a):
    print(*a, flush=True)


KN, KD = int(sys.argv[1]), int(sys.argv[2])
kap = (arb(KN) / KD).sqrt()
a = arb(1) / 4
m = arb(2).sqrt()
h0 = (2 * a).sqrt()


def must(cond, msg):
    if not cond:
        raise SystemExit("CHECK FAILED: " + msg)


def ball(lo, hi):
    return arb(lo).union(arb(hi))


# ---------------------------------------------------------------- forward duals
class D:
    __slots__ = ("v", "d")

    def __init__(s, v, d=None):
        s.v = v if isinstance(v, arb) else arb(v)
        s.d = d if d is not None else [arb(0)] * 3

    @staticmethod
    def lift(x):
        return x if isinstance(x, D) else D(x)

    def __add__(s, o):
        if isinstance(o, Node):
            return NotImplemented
        o = D.lift(o)
        return D(s.v + o.v, [x + y for x, y in zip(s.d, o.d)])
    __radd__ = __add__

    def __neg__(s):
        return D(-s.v, [-x for x in s.d])

    def __sub__(s, o):
        if isinstance(o, Node):
            return NotImplemented
        o = D.lift(o)
        return D(s.v - o.v, [x - y for x, y in zip(s.d, o.d)])

    def __rsub__(s, o):
        return D.lift(o) - s

    def __mul__(s, o):
        if isinstance(o, Node):
            return NotImplemented
        o = D.lift(o)
        return D(s.v * o.v, [s.v * y + x * o.v for x, y in zip(s.d, o.d)])
    __rmul__ = __mul__

    def __truediv__(s, o):
        if isinstance(o, Node):
            return NotImplemented
        o = D.lift(o)
        q = s.v / o.v
        return D(q, [(x - q * y) / o.v for x, y in zip(s.d, o.d)])

    def __rtruediv__(s, o):
        return D.lift(o) / s

    def parts(s):
        return [s.v] + s.d


ZERO = D(0)


# ---------------------------------------------------------------- Taylor series graph
class Node:
    def __init__(s, tape, fn):
        s.c = []
        s.fn = fn
        if fn is not None:
            tape.append(s)

    def __add__(s, o):
        o = s.tape_const(o)
        return s.mk(lambda k: s.c[k] + o.c[k])
    __radd__ = __add__

    def __sub__(s, o):
        o = s.tape_const(o)
        return s.mk(lambda k: s.c[k] - o.c[k])

    def __rsub__(s, o):
        o = s.tape_const(o)
        return s.mk(lambda k: o.c[k] - s.c[k])

    def __neg__(s):
        return s.mk(lambda k: -s.c[k])

    def __mul__(s, o):
        if not isinstance(o, Node):
            o = D.lift(o)
            return s.mk(lambda k: s.c[k] * o)
        return s.mk(lambda k: sum((s.c[j] * o.c[k - j] for j in range(k + 1)), ZERO))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = s.tape_const(o)
        me = Node(s.T.nodes, None)
        me.T = s.T
        me.fn = lambda k: (s.c[k] - sum((o.c[j] * me.c[k - j] for j in range(1, k + 1)), ZERO)) / o.c[0]
        s.T.nodes.append(me)
        return me

    def __rtruediv__(s, o):
        return s.tape_const(o) / s

    def mk(s, fn):
        n = Node(s.T.nodes, fn)
        n.T = s.T
        return n

    def tape_const(s, o):
        if isinstance(o, Node):
            return o
        o = D.lift(o)
        return s.mk(lambda k: o if k == 0 else ZERO)


class Tape:
    def __init__(s):
        s.nodes = []

    def leaf(s, coeffs):
        n = Node(s.nodes, None)
        n.T = s
        n.c = list(coeffs)
        return n


def taylor(f, t, y, order):
    """Taylor coefficients 0..order of the solution of y' = f(t,y) through (t,y)."""
    T = Tape()
    tn = T.leaf([D.lift(t), D(1)] + [ZERO] * order)
    ys = [T.leaf([yi]) for yi in y]
    rhs = f(tn, ys)
    for k in range(order):
        for n in T.nodes:
            if n.fn is not None:
                n.c.append(n.fn(k))
        for yi, fi in zip(ys, rhs):
            yi.c.append(fi.c[k] / (k + 1))
    return [yi.c for yi in ys]


def jet(expr, f, t, y, order):
    """Taylor coefficients of expr(t,y(t)) along the solution through (t,y)."""
    co = taylor(f, t, y, order)
    T = Tape()
    tn = T.leaf([D.lift(t), D(1)] + [ZERO] * order)
    ys = [T.leaf(c) for c in co]
    e = expr(tn, ys)
    for k in range(order + 1):
        for n in T.nodes:
            if n.fn is not None:
                n.c.append(n.fn(k))
    return e.c


def horner(c, h):
    r = c[-1]
    for x in reversed(c[:-1]):
        r = r * h + x
    return r


def evalf(f, t, y):
    T = Tape()
    tn = T.leaf([D.lift(t)])
    ys = [T.leaf([yi]) for yi in y]
    rhs = f(tn, ys)
    for n in T.nodes:
        if n.fn is not None:
            n.c.append(n.fn(0))
    return [r.c[0] for r in rhs]


def apriori(f, t, H, y):
    """A box B with y + [0,H] f([t,t+H],B) inside B (Picard), so the solution stays in B."""
    Ti = D(ball(t, t + H))
    Hi = D(ball(0, H))
    B = [yi + Hi * fi for yi, fi in zip(y, evalf(f, Ti, y))]

    def inflate(x):
        def g(z):
            return z + arb(0, 1) * (z.rad() / 2 + arb("1e-50"))
        return D(g(x.v), [g(z) for z in x.d])
    B = [inflate(b) for b in B]
    for it in range(60):
        B1 = [yi + Hi * fi for yi, fi in zip(y, evalf(f, Ti, B))]
        must(all(q.is_finite() for b in B1 for q in b.parts()), "a priori box stays finite")
        if all(p.contains(q) for b, b1 in zip(B, B1) for p, q in zip(b.parts(), b1.parts())):
            return B1
        B = [inflate(b1) for b1 in B1]
    raise SystemExit("CHECK FAILED: no a priori box")


def step(f, t, H, y, Hval=None):
    """Enclosure of y(t+Hval), Hval in [0,H] (default H), and of the whole step."""
    B = apriori(f, t, H, y)
    c = taylor(f, D(arb(t)), y, K - 1)
    rem = taylor(f, D(ball(t, t + H)), B, K)
    full = [ci + [ri[K]] for ci, ri in zip(c, rem)]
    hv = D(arb(H) if Hval is None else Hval)
    return [horner(ci, hv) for ci in full], B


def integrate(f, t, t1, y, stepf, record=None):
    """t, t1 exact rationals."""
    while t < t1:
        H = min(stepf(t), t1 - t)
        ynew, B = step(f, t, H, y)
        if record is not None:
            record.append((t, H, y, B))
        y = ynew
        t = t + H
    return y


# ---------------------------------------------------------------- the two ODEs
def rhs_II(G):
    def f(r, y):
        h, De, w = y
        r2 = r * r
        p = 1 - r2
        Em = p * (2 * m) - kap
        inv = 1 / h
        rh = (-h + inv * (2 * a) - r2 * inv * (4 * a) + r * (G - De * (a / 2)) / Em * 4
              - r2 * h / Em * (4 * m) - r2 * h / p * 4)
        dh = rh / r
        dD = r * w * 2 + Em * inv * 2
        inv2 = inv * inv
        rw = (G + De * (a / 2) - w * (a / 2)) * inv2 * 4 + r2 * (inv2 * a + 1 / p) * w * 4
        return [dh, dD, rw / r]
    return f


def rhs_I(G, qs):
    """tau in [0,1], q = qs (1-tau), dY/dtau = a qs/(2 g)."""
    def f(tau, y):
        Y = y[0]
        g = (1 - tau) * Y * qs + G / m
        return [(1 / g) * (qs * (a / 2))]
    return f


# ---------------------------------------------------------------- expansion at r = 0
def pmul(x, y, n=None):
    L = len(x) + len(y) - 1
    if n is not None:
        L = min(L, n)
    return [sum((x[j] * y[k - j] for j in range(max(0, k - len(y) + 1), min(k + 1, len(x)))), ZERO)
            for k in range(L)]


def padd(*ps):
    L = max(len(p) for p in ps)
    return [sum((p[k] for p in ps if k < len(p)), ZERO) for k in range(L)]


def pscale(c, p):
    return [c * x for x in p]


def pinv(x, n):
    r = [1 / x[0]]
    for k in range(1, n):
        r.append(-sum((x[j] * r[k - j] for j in range(1, k + 1) if j < len(x)), ZERO) / x[0])
    return r


def series(G, D0):
    """Coefficients of h, Delta, w up to degree N."""
    n = N + 1
    Emp = [D(2 * m - kap), ZERO, D(-2 * m)]
    pp = [D(1), ZERO, D(-1)]
    iEm, ip = pinv(Emp, n), pinv(pp, n)
    h = [D(h0)]
    De = [D0]
    w = [(G * 2 + D0 * a) / a]
    for k in range(1, n):
        ih = pinv(h, k)
        src = padd([ZERO] + pscale(D(2), w), pscale(D(2), pmul(Emp, ih, k)))
        De.append((src[k - 1] if k - 1 < len(src) else ZERO) / k)

        def E_h(hk):
            hh = h + [hk]
            ih = pinv(hh, k + 1)
            S = padd([ZERO] + pscale(D(4), pmul(padd([G], pscale(D(-a / 2), De)), iEm, k)),
                     [ZERO, ZERO] + pscale(D(-4 * m), pmul(hh, iEm, max(k - 1, 1))),
                     [ZERO, ZERO] + pscale(D(-4), pmul(hh, ip, max(k - 1, 1))))
            lhs = k * hk + hh[k]
            two = padd([D(2 * a)], [ZERO, ZERO, D(-4 * a)])
            return lhs - pmul(two, ih, k + 1)[k] - (S[k] if k < len(S) else ZERO)
        h.append(-E_h(ZERO) / (k + 2))

        def E_w(wk):
            ww = w + [wk]
            h2 = pmul(h, h, k + 1)
            dw = [i * ww[i] for i in range(k + 1)]          # r w'
            lhs = pmul(h2, dw, k + 1)[k]
            rhs = (G * 4 if k == 0 else ZERO) + De[k] * (2 * a) - ww[k] * (2 * a)
            c = padd([D(a)], pmul(h2, ip, k + 1))
            if k >= 2:
                rhs = rhs + 4 * pmul(c, ww, k - 1)[k - 2]
            return lhs - rhs
        w.append(-E_w(ZERO) / (2 * a * (k + 1)))
    return h, De, w


def peval(p, r):
    return horner(p, D.lift(r))


def tail_abs(P, lead, r0):
    """[value, partials] bounds of |sum_{k>=lead} P_k r^{k-lead}| on [0,r0]."""
    out = []
    for i in range(4):
        s = arb(0)
        for k in range(len(P) - 1, lead - 1, -1):
            s = s * r0 + abs(P[k].parts()[i])
        out.append(s.abs_upper())
    return out


def quot_bound(tp, Q):
    """bounds of |P/Q| and |d(P/Q)| from bounds tp of |P|, |dP| and an enclosure Q."""
    qmin = Q.v.abs_lower()
    must(qmin > 0, "denominator in the residual")
    v = tp[0] / qmin
    return v.abs_upper(), [((tp[i + 1] + v * Q.d[i].abs_upper()) / qmin).abs_upper() for i in range(3)]


def expansion(G, D0, check=False):
    """Enclosure of (h, Delta, w) and partials at R0, with proved tail."""
    h, De, w = series(G, D0)
    r0 = arb(R0)
    Emp = [D(2 * m - kap), ZERO, D(-2 * m)]
    pp = [D(1), ZERO, D(-1)]
    r = [ZERO, D(1)]
    r2 = [ZERO, ZERO, D(1)]
    rdh = [i * h[i] for i in range(len(h))]
    dDe = [i * De[i] for i in range(1, len(De))]
    rdw = [i * w[i] for i in range(len(w))]
    pE = pmul(pp, Emp)
    h2 = pmul(h, h)
    P1 = padd(pmul(pmul(pE, h), padd(rdh, h)),
              pscale(D(-2 * a), pmul(pE, padd([D(1)], pscale(D(-2), r2)))),
              pscale(D(-4), pmul(pmul(r, padd([G], pscale(D(-a / 2), De))), pmul(pp, h))),
              pscale(D(4 * m), pmul(r2, pmul(h2, pp))),
              pscale(D(4), pmul(r2, pmul(h2, Emp))))
    P3 = padd(pmul(h, dDe), pscale(D(-2), pmul(pmul(r, w), h)), pscale(D(-2), Emp))
    inner = padd(pmul(h2, rdw), [G * (-4)], pscale(D(-2 * a), De), pscale(D(2 * a), w))
    P2 = padd(pmul(pp, inner), pscale(D(-4), pmul(r2, pmul(padd(pscale(D(a), pp), h2), w))))

    # the recursion must annihilate the low coefficients of the residuals
    for P, upto in ((P1, N), (P2, N), (P3, N - 1)):
        for k in range(upto + 1):
            must(all(x.contains(0) and x.abs_upper() * arb(R0) ** k < arb("1e-15") for x in P[k].parts()),
                 "low residual coefficient does not vanish")

    rr = D(ball(0, R0))
    hb, Db, wb = peval(h, rr), peval(De, rr), peval(w, rr)
    Em = D(2 * m - kap) - rr * rr * D(2 * m)
    p = 1 - rr * rr
    must(hb.v > 0 and Em.v > 0 and p.v > 0, "positivity on [0,r0]")
    R1, dR1 = quot_bound(tail_abs(P1, N + 1, r0), p * Em * hb)
    R3, dR3 = quot_bound(tail_abs(P3, N, r0), hb)
    R2, dR2 = quot_bound(tail_abs(P2, N + 1, r0), p * hb * hb)

    pw = r0 ** (N + 1)
    eps = [arb("1e-3")] * 3   # trial radii of the box in which the Lipschitz constants are taken
    for it in range(3):
        H = hb.v + arb(0, 1) * (eps[0] * pw)
        Dl = Db.v + arb(0, 1) * (eps[1] * pw)
        W = wb.v + arb(0, 1) * (eps[2] * pw)
        x, x2 = rr.v, rr.v * rr.v
        em, pv = Em.v, p.v
        must(H > 0, "h positive in the box")
        core = G.v + a * Dl / 2 - a * W / 2
        L11 = (1 - 2 * a * (1 - 2 * x2) / H ** 2 - 4 * m * x2 / em - 4 * x2 / pv).abs_upper()
        L12 = (2 * a * x / em).abs_upper()
        Lwh = (-8 * core / H ** 3 - 8 * x2 * a * W / H ** 3).abs_upper()
        LwD = (2 * a / H ** 2).abs_upper()
        Lww = (1 - 2 * a / H ** 2 + 4 * x2 * (a / H ** 2 + 1 / pv)).abs_upper()
        L31 = (2 * em / H ** 2).abs_upper()

        def bound(b1, b2, b3, e1, e2, e3):
            n1 = (b1 + L11 * e1 + L12 * e2) / (N + 3)
            n3 = (b3 + Lwh * e1 + LwD * e2 + Lww * e3) / (N + 2)
            n2 = b2 / (N + 1) + L31 * e1 * r0 / (N + 2) + 2 * e3 * r0 ** 2 / (N + 3)
            return [n1.abs_upper(), n2.abs_upper(), n3.abs_upper()]

        def solve(b1, b2, b3):
            if b1 == 0 and b2 == 0 and b3 == 0:      # linear contraction without source
                return [arb(0)] * 3
            e = [arb(0)] * 3
            for j in range(30):
                e = bound(b1, b2, b3, *e)
            e = [(x * arb("1.01")).abs_upper() for x in e]
            nxt = bound(b1, b2, b3, *e)
            must(all(u < v for u, v in zip(nxt, e)), "contraction at r = 0")
            return e
        new = solve(R1, R3, R2)
        if all(u < v for u, v in zip(new, eps)):
            break
        eps = [2 * u for u in new]
    else:
        raise SystemExit("CHECK FAILED: Lipschitz box never contained the tail ball")
    must(all(u < v for u, v in zip(new, eps)), "the tail ball lies in the box of the Lipschitz constants")
    e1, e2, e3 = new

    # sensitivities: error of dy/dtheta
    zh, zD, zw = [peval(h, rr).d, peval(De, rr).d, peval(w, rr).d]
    Hhh1 = (4 * a * (1 - 2 * x2) / H ** 3).abs_upper()
    Whh = (24 * core / H ** 4 + 24 * x2 * a * W / H ** 4).abs_upper()
    WhD = (4 * a / H ** 3).abs_upper()
    Whw = (4 * a / H ** 3 - 8 * x2 * a / H ** 3).abs_upper()
    WGh = (8 / H ** 3).abs_upper()
    Hhh3 = (4 * em / H ** 3).abs_upper()
    dlt = []
    for i in range(2):          # the parameters Gamma, D0; s does not enter at r = 0
        z1, z2, z3 = zh[i].abs_upper(), zD[i].abs_upper(), zw[i].abs_upper()
        b1 = dR1[i] + Hhh1 * e1 * z1
        b3 = (dR2[i] + Whh * e1 * z1 + WhD * (e1 * z2 + e2 * z1) + Whw * (e1 * z3 + e3 * z1)
              + WGh * e1 * G.d[i].abs_upper())
        b2 = dR3[i] + Hhh3 * e1 * z1 * r0
        dlt.append(solve(b1.abs_upper(), b2.abs_upper(), b3.abs_upper()))
    dlt.append([arb(0)] * 3)
    if check:
        say("  expansion: degree %d, r0 = %s, tail |h-h_N| <= %s r^%d, |Delta| %s, |w| %s" %
            (N, R0, e1.str(3, radius=False), N + 1, e2.str(3, radius=False), e3.str(3, radius=False)))
        say("  h0 = %s  w0 = %s  h1 = %s  w1 = %s" % tuple(x.v.str(12) for x in (h[0], w[0], h[1], w[1])))
        say("  |h_k| r0^k, k=10,20,30,40:", [(abs(h[k].v) * r0 ** k).str(3, radius=False) for k in (10, 20, 30, 40)])

    def at(ser, e, de, r):
        v = peval(ser, D(r))
        rad = arb(r) ** (N + 1)
        return D(v.v + arb(0, 1) * e * rad, [v.d[i] + arb(0, 1) * de[i] * rad for i in range(3)])

    def state(r):
        return [at(h, e1, [d[0] for d in dlt], r), at(De, e2, [d[1] for d in dlt], r),
                at(w, e3, [d[2] for d in dlt], r)]
    info = dict(h=h, D=De, w=w, eps=(e1, e2, e3))
    return state, info


def stepII(t):
    return min(HMAX, t / 6)


def F_and_J(X, record=None, recI=None, check=False):
    """X = three balls.  Returns F (balls) and the Jacobian over X."""
    Gv, D0v, sv = X
    G = D(Gv, [arb(1), arb(0), arb(0)])
    D0 = D(D0v, [arb(0), arb(1), arb(0)])
    state, info = expansion(G, D0, check)
    y = state(arb(R0))
    f = rhs_II(G)
    # integrate to the lower end of the s-interval (a dyadic number), then one interval step
    lo = sv.mid() - arb(sv.rad())
    lom = fmpq(int((lo.mid() * 2 ** 150).floor().unique_fmpz()), 2 ** 150)
    must(arb(lom) <= lo, "dyadic lower end")
    wid = fmpq(int(((sv.mid() + arb(sv.rad()) - arb(lom)).abs_upper() * 2 ** 150).ceil().unique_fmpz()) + 1, 2 ** 150)
    y = integrate(f, R0, lom, y, stepII, record)
    ystart = y
    y, B = step(f, lom, wid, y, Hval=sv - arb(lom))
    if record is not None:
        say("  last step: recorded start value encloses y(lower end) in the published program: %s" % all(u.v.contains(v.v) for u, v in zip(y, ystart)))
        record.append((lom, wid, ystart, B))
    dy = evalf(f, D(sv), [D(c.v) for c in y])
    y = [D(c.v, [c.d[0], c.d[1], dc.v]) for c, dc in zip(y, dy)]
    s = D(sv, [arb(0), arb(0), arb(1)])
    h, De, w = y
    F1 = s * s * (2 * m) - kap - s * h * w
    Y = De * (a / (2 * (m - kap)))
    qs = 1 - s * s * 2
    F2 = s * h - G / m - qs * Y
    fI = rhs_I(G, qs)
    nI = 24
    z = [Y]
    for i in range(nI):
        t, H = fmpq(i, nI), fmpq(1, nI)
        znew, B = step(fI, t, H, z)
        if recI is not None:
            recI.append((t, H, z, B))
        z = znew
    F = [F1, F2, z[0]]
    return [x.v for x in F], [x.d for x in F], info


def main():
    Gam, Del, ps = [fmpq(int(round(float(x) * 10 ** 12)), 10 ** 12) for x in sys.argv[3:6]]
    say("kappa^2 = %d/%d, kappa = %s, a = 1/4, m = sqrt 2; precision %d bits" % (KN, KD, kap.str(20), flint.ctx.prec))
    xb = [arb(Gam), arb(Del), (1 - arb(ps)).sqrt().mid()]
    # --- non-rigorous Newton iterations to find the centre
    for it in range(5):
        F, J, _ = F_and_J(xb)
        M = flint.arb_mat([[J[i][j].mid() for j in range(3)] for i in range(3)])
        dx = M.solve(flint.arb_mat([[F[i].mid()] for i in range(3)]))
        xb = [(xb[i] - dx[i, 0]).mid() for i in range(3)]
        size = max(abs(float(dx[i, 0].mid())) for i in range(3))
        say("newton %d: step %.2e   (%.0f s)" % (it, size, time.time() - T0))
        if size < 1e-30:
            break
    # --- Krawczyk
    rad = arb("1e-20")
    X = [x + arb(0, 1) * rad for x in xb]
    say("Krawczyk box: centre", [x.str(30, radius=False) for x in xb], "radius 1e-20")
    Fm, Jm, _ = F_and_J(xb, check=True)
    say("  F(centre) =", [f.str(5) for f in Fm])
    _, J, _ = F_and_J(X)
    Jmid = flint.arb_mat([[J[i][j].mid() for j in range(3)] for i in range(3)])
    say("  J over the box =")
    for i in range(3):
        say("    ", [J[i][j].str(12) for j in range(3)])
    C = Jmid.inv()
    C = flint.arb_mat([[C[i, j].mid() for j in range(3)] for i in range(3)])
    R = C * flint.arb_mat(J)
    E = flint.arb_mat([[(1 if i == j else 0) - R[i, j] for j in range(3)] for i in range(3)])
    dX = flint.arb_mat([[X[i] - xb[i]] for i in range(3)])
    Kr = flint.arb_mat([[xb[i]] for i in range(3)]) - C * flint.arb_mat([[f] for f in Fm]) + E * dX
    Kr = [Kr[i, 0] for i in range(3)]
    for i, n in enumerate(("Gamma", "D0", "s")):
        say("  K(X)_%s - centre = %s" % (n, (Kr[i] - xb[i]).str(5)))
    must(all(X[i].contains_interior(Kr[i]) for i in range(3)), "K(X) in the interior of X")
    norm = max(sum(E[i, j].abs_upper() for j in range(3)) for i in range(3))
    say("KRAWCZYK: K(X) lies in the interior of X; ||I - C J(X)||_inf <= %s  => unique zero in X" % norm.str(5))
    G, D0, s = Kr
    pstar = 1 - s * s
    say("Gamma  =", G.str(36))
    say("Delta1 =", D0.str(36))
    say("sqrt(1-p*) =", s.str(36))
    say("p*     =", pstar.str(36))

    # ------------------------------------------------------ inequalities
    say("--- sign conditions on the enclosed solution   (%.0f s)" % (time.time() - T0))
    rec, recI = [], []
    F_and_J(Kr, record=rec, recI=recI)
    f = rhs_II(D(G))
    _, info = expansion(D(G), D(D0))
    # on [0,r0]
    e1, e2, e3 = info["eps"]
    r0 = arb(R0)
    pw = r0 ** (N + 1)
    n0 = 32
    minh, maxS, minS2 = arb(10), arb(-10), arb(10)
    for i in range(n0):
        rr = ball(R0 * i / n0, R0 * (i + 1) / n0)
        hb = peval(info["h"], rr).v + arb(0, 1) * e1 * pw
        wb = peval(info["w"], rr).v + arb(0, 1) * e3 * pw
        S = 2 * m * rr * rr - kap - rr * hb * wb
        must(hb > 0 and S < 0 and S + 2 * kap > 0, "signs on [0,r0]")
        minh = min(minh, hb.lower())
        maxS = max(maxS, S.upper())
        minS2 = min(minS2, (S + 2 * kap).lower())
    say("[0,r0]: h >= %s, S <= %s, S+2kappa >= %s" % (minh.str(6), maxS.str(6), minS2.str(6)))

    def Sexpr(r, y):
        return r * r * (2 * m) - kap - r * y[0] * y[2]

    pieces = []            # (t, t_end, range of state)
    for (t, H, y, B) in rec:
        # subdivide the step for sharper ranges
        nsub = 8
        for i in range(nsub):
            t0, hh = t + H * i / nsub, H / nsub
            ycur = y if i == 0 else ycur_next
            ycur_next, Bs = step(f, t0, hh, [D(c.v) for c in ycur])
            pieces.append((t0, t0 + hh, Bs))
    r1 = None
    for (t0, t1, B) in reversed(pieces):
        S2 = 2 * jet(Sexpr, f, D(ball(t0, t1)), B, 2)[2].v
        if S2 < 0:
            r1 = t0
        else:
            break
    must(r1 is not None, "S'' < 0 near s")
    worst2 = arb(-1e9)
    maxSb, minh, minS2 = arb(-10), arb(10), arb(10)
    for (t0, t1, B) in pieces:
        rr = ball(t0, t1)
        hb, wb = B[0].v, B[2].v
        S = 2 * m * rr * rr - kap - rr * hb * wb
        must(hb > 0, "h > 0")
        must(S + 2 * kap > 0, "S + 2 kappa > 0")
        minh = min(minh, hb.lower())
        minS2 = min(minS2, (S + 2 * kap).lower())
        if t0 >= r1:
            S2 = 2 * jet(Sexpr, f, D(rr), B, 2)[2].v
            must(S2 < 0, "S'' < 0")
            worst2 = max(worst2, S2.upper())
        else:
            must(S < 0, "S < 0 below r1")
            maxSb = max(maxSb, S.upper())
    must(arb(pieces[-1][1]) >= s, "the pieces cover [r0,s]")
    say("[r0,s]: %d pieces; h >= %s; S+2kappa >= %s" % (len(pieces), minh.str(6), minS2.str(6)))
    say("        S <= %s on [r0, %s]; S'' <= %s on [%s, s]" % (maxSb.str(6), float(r1), worst2.str(6), float(r1)))
    tl, wl, _, Bl = rec[-1]
    end = jet(Sexpr, f, D(ball(tl, tl + wl)), [D(c.v) for c in Bl], 1)
    say("        check: S(s) = %s, S'(s) = %s (both contain 0)" % (end[0].v.str(5), end[1].v.str(5)))
    must(end[0].v.contains(0) and end[1].v.contains(0), "smooth fit")
    # exact value of the slack's second derivative in p at p*+ (first derivative zero, so d2/dp2 = (d2/dr2)/(4 r^2))
    tl, wl, _, Bl = rec[-1]
    d2p = 2 * jet(Sexpr, f, D(ball(tl, tl + wl)), [D(c.v) for c in Bl], 2)[2].v / (4 * s * s)
    exact = -8 * m * (m - kap) / (pstar * (2 * m * pstar - kap))
    must(d2p.is_finite() and d2p < 0 and d2p.overlaps(exact), "second derivative of the slack at p*")
    say("d2S/dp2 at p*+: computed %s, -8m(m-kappa)/(p*(2m p*-kappa)) = %s" % (d2p.str(12), exact.str(12)))
    ming, maxY = arb(10), arb(-10)
    qs = 1 - 2 * s * s
    for (t, H, z, B) in recI:
        g = G / m + qs * (1 - ball(t, t + H)) * B[0].v
        must(g > 0, "g > 0 in region I")
        ming = min(ming, g.lower())
        maxY = max(maxY, B[0].v.upper())
    must(G > 0 and pstar > arb("0.5") and pstar < 1, "range of the unknowns")
    say("region I: g >= %s (hence x_+ = g/p > 0)" % ming.str(6))
    say("ALL SIGN CONDITIONS VERIFIED   (%.0f s)" % (time.time() - T0))

    # ------------------------------------------------------ invariant law
    say("--- invariant law, error variance")
    r_q = fmpq(1, 2 ** 30)
    state, info = expansion(D(G), D(D0))
    y = [D(c.v) for c in state(arb(r_q))]
    e1 = info["eps"][0]
    rr = ball(0, r_q)
    hser = info["h"]
    hb = peval(hser, rr).v + arb(0, 1) * e1 * arb(r_q) ** (N + 1)
    quo = peval(hser[1:], rr).v + arb(0, 1) * e1 * arb(r_q) ** N      # (h-h0)/r
    dPsi = -quo * (hb + h0) / hb ** 2 - 4 * a * rr / hb ** 2
    nu_r = 2 * (rr * dPsi).exp() / hb ** 2                               # nu on [0,r_q]
    nu1 = 2 * (arb(r_q) * dPsi).exp() / y[0].v ** 2
    Z0 = arb(r_q) * nu_r
    y += [D(nu1), D(Z0), D(Z0 * 8 * (1 - rr * rr) * rr * rr),
          D(Z0 * rr * hb * (2 * m * (1 - rr * rr) - kap) / (1 - rr * rr)), D(Z0 * 8 * rr * rr * hb * hb)]
    base = rhs_II(D(G))

    def fq(r, z):
        h, De, w, nu = z[0], z[1], z[2], z[3]
        dh, dD, dw = base(r, [h, De, w])
        r2 = r * r
        p = 1 - r2
        lin = (1 - r2 * 2) * (2 * a) - h * h
        dnu = nu * (lin / (r * h * h) - dh / h * 2)
        g = r * h
        return [dh, dD, dw, dnu, nu, nu * p * r2 * 8, nu * g / p * (p * (2 * m) - kap), nu * g * g * (4 * m * m)]

    sl = s.mid() - arb(s.rad())
    slq = fmpq(int((sl.mid() * 2 ** 150).floor().unique_fmpz()), 2 ** 150)
    wid = fmpq(int(((s.mid() + arb(s.rad()) - arb(slq)).abs_upper() * 2 ** 150).ceil().unique_fmpz()) + 1, 2 ** 150)
    y = integrate(fq, r_q, slq, y, lambda t: min(HMAX, t / 8))
    y, _ = step(fq, slq, wid, y, Hval=s - arb(slq))
    nuII, ZII, VII, PII, LII = [c.v for c in y[3:]]

    def fIq(p, z):
        Y, n = z[0], z[1]
        g = G / m - (1 - p * 2) * Y
        dY = (1 / g) * (-a)
        dn = n * ((p * 2 - 1) * a / (g * g) - Y / g * 4)
        pay = g * (2 * (m - kap))
        return [dY, dn, n, n * p * (1 - p) * 8, n * pay, n * g * g * (4 * m * m)]

    pl = pstar.mid() - arb(pstar.rad())
    plq = fmpq(int((pl.mid() * 2 ** 150).floor().unique_fmpz()), 2 ** 150)
    widp = fmpq(int(((pstar.mid() + arb(pstar.rad()) - arb(plq)).abs_upper() * 2 ** 150).ceil().unique_fmpz()) + 1, 2 ** 150)
    z = [D(0), D(1), D(0), D(0), D(0), D(0)]
    z = integrate(fIq, fmpq(1, 2), plq, z, lambda t: fmpq(1, 128))
    z, _ = step(fIq, plq, widp, z, Hval=pstar - arb(plq))
    nI, ZI, VI, PI, LI = [c.v for c in z[1:]]
    say("  quadratures II:", [x.str(5) for x in (nuII, ZII, VII, PII, LII)])
    say("  quadratures I:", [x.str(5) for x in (nI, ZI, VI, PI, LI)])
    lam = nI * 2 * s / nuII
    Z = ZI + lam * ZII
    V = (VI + lam * VII) / Z
    Pi = (PI + lam * PII) / Z
    L2 = (LI + lam * LII) / Z
    say("error variance V = %s" % V.str(20))
    say("surplus from the invariant law = %s" % Pi.str(20))
    say("E lambda^2 = %s,  2a(V0-V) = %s" % (L2.str(20), (2 * a * (2 - V)).str(20)))
    say("mass of the invariant law above p* (both sides) = %s" % (lam * ZII / Z).str(10))
    must(all(x.is_finite() for x in (V, Pi, L2)), "finite quadratures")
    must(Pi.overlaps(G), "surplus from the law equals Gamma")
    must(L2.overlaps(2 * a * (2 - V)), "innovation identity")
    say("consistency: the law reproduces Gamma and E lambda^2 = 2a(V0-V)")
    say("done in %.0f s" % (time.time() - T0))


if __name__ == "__main__":
    main()
