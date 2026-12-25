#!/usr/bin/env python3
"""Tests of cert825_second.py against a separate floating-point/mpmath evaluation written straight from the text.

1. phi: the theta-formula of Lemma rq:lem:prob and an integral of phi_X (Bessel functions) in mpmath, 20 digits.
2. saddle system rq:eq:saddle in its original form (p0, e0 by quadrature, d/dalpha by differences) at the enclosed root.
3. containment: on random cells and random v in a piece, D from the text's formulas is below the bound of the cell,
   and Gamma is below the tangent bound.
4. negative controls: with a false claim (sanction 3 per cent too small, or alpha off its value) the program must fail.

    validate.py SEED V STAGE      e.g.  validate.py 7 1/5 3
"""
import random, sys
import mpmath as mp
import cert825_second as c
from cert825_second import Q, qa, arb, Piece, Model, Base, start_value, hull

mp.mp.dps = 20
a, kk, f, tau, T = mp.mpf(3)/10, mp.mpf(1)/20, mp.mpf(1)/5, mp.mpf(1)/10, mp.mpf("7.50667866457336")


def m(x):
    return mp.mpf(x.mid().str(20, radius=False))


def has(ball, x, slack=mp.mpf("1e-16")):
    return abs(m(ball) - x) <= mp.mpf(ball.rad().str(10, radius=False)) * (1 + mp.mpf("1e-8")) + slack * (1 + abs(x))


def p_text(q1, q2, rho):
    g = lambda t: mp.exp(-rho / (2 * (q1 * mp.cos(t) ** 2 - q2 * mp.sin(t) ** 2)))
    h = mp.atan(mp.sqrt(q1 / q2))
    return 2 / mp.pi * mp.quad(g, [0, h / 2, h * (1 - mp.mpf(10) ** -18)])


def e_text(q1, q2, rho):
    om = lambda t: q1 * mp.cos(t) ** 2 - q2 * mp.sin(t) ** 2
    h = mp.atan(mp.sqrt(q1 / q2))
    return 2 / mp.pi * mp.quad(lambda t: om(t) * mp.exp(-rho / (2 * om(t))), [0, h / 2, h * (1 - mp.mpf(10) ** -18)])


class Text:
    """the text's quantities at v, with given alpha, kappa"""

    def __init__(s, v, al, ka):
        s.l = l = mp.sqrt(1 - 2 * a * v); s.d = d = 1 / v - a; s.I0 = l / (2 * d)
        s.s2 = tau ** 2 + v - l * l / (2 * d); s.J0 = l - l * l / (2 * T * v); s.B = s.J0 - kk * T - f
        GL = 1 - l / (2 * a * T * v * v); s.cp = 1 / GL; s.a0 = -l / (a * GL); s.al, s.ka, s.v = al, ka, v
        s.set(al)
        s.p0 = p_text(*s.q(0, s.s2), 2 * ka + al / s.s2); s.z = s.B / s.p0

    def set(s, al):
        s.cm = -(s.d / s.l) * (al - s.a0); s.be = mp.sqrt(s.cp ** 2 / (2 * a) + s.cm ** 2 / (2 * s.d)); s.aa = al

    def q(s, C, V):
        t = 2 * s.be * C / s.s2 + s.aa * V / s.s2 ** 2; De = s.be ** 2 * (V - C * C) / s.s2 ** 2
        r = mp.sqrt(t * t + 4 * De); return (r + t) / 2, (r - t) / 2

    def e0(s, al, ka):
        s.set(al); r = e_text(*s.q(0, s.s2), 2 * ka + al / s.s2); s.set(s.al); return r

    def G(s, L, I):
        P = mp.matrix(2, 2); P[0, 0] = (1 - L * L) / (2 * a); P[0, 1] = P[1, 0] = (P[0, 0] - L * I) / (a + s.d)
        P[1, 1] = (2 * P[0, 1] - I * I) / (2 * s.d)
        if P[0, 0] <= 0 or mp.det(P) <= 0:
            return None
        g = mp.matrix([L, I]); return L - (g.T * mp.lu_solve(P, g))[0] / (2 * T) - s.J0

    def D(s, L, I):
        g = s.G(L, I)
        if g is None:
            return None, None
        C = (s.cp / (2 * a) * (L - s.l) + s.cm * (I - s.I0)) / s.be
        V = s.s2 - s.l / a * (L - s.l) - 2 * s.l * (I - s.I0)
        return g + s.B, g - s.z * (p_text(*s.q(C, V), 2 * s.ka + s.al / s.s2) - s.p0)


def main(seed, v0, stage):
    rnd = random.Random(seed); bad = 0; v0 = Q(v0); w = Q(1, 80000)
    # 1
    for _ in range(4 if stage == 1 else 0):
        X, Y = mp.mpf(rnd.uniform(1.2, 9)), mp.mpf(rnd.uniform(1.2, 12))
        ph = m(Base(arb(str(X)), arb(str(Y))).lp.exp())
        t1 = p_text(1 / (2 * X), 1 / (2 * Y), 1)
        t2 = mp.quad(lambda x: mp.sqrt(Y / x) * mp.exp((Y - x) / 2) * (mp.besselk(0, (x + Y) / 2) + mp.besselk(1, (x + Y) / 2)), [X, X + 5, X + 20, X + 60]) / (2 * mp.pi)
        bad += abs(ph / t1 - 1) > 1e-14 or abs(ph / t2 - 1) > 1e-14
    if stage == 1:
        print("phi against two other integrals: bad =", bad)
        print("BAD" if bad else "OK"); return bad
    x = start_value(v0); P = Piece(v0, v0 + w, x, Q(1, 500), 7)
    # 2 and 3
    M = {}; bs = 0
    for lam in (Q(0), Q(1), Q(rnd.randrange(1, 99), 100)):
        v = v0 + lam * w; x = c.newton_float(qa(v), P.root); al, ka = m(x[0]), m(x[1])
        t = Text(mp.mpf(v.numerator) / v.denominator, al, ka); M[lam] = t
        if stage != 2:
            continue
        eq1 = (1 - ka * t.B) * t.p0 - t.B * t.e0(al, ka); h = mp.mpf("1e-7")
        eq2 = (t.e0(al + h, ka) - t.e0(al - h, ka)) / (2 * h)
        bs += abs(eq1 / t.p0) > 1e-13 or abs(eq2 / t.p0) > 1e-11 or not has(P.Va, al) or not has(P.Vk, ka)
    if stage == 2:
        print("saddle system of the text at the root: bad =", bs)
    bad += bs
    n = [0, 0]; bc = 0; tight = mp.inf
    if stage == 2:
        print("BAD" if bad else "OK"); return bad
    while stage == 3 and n[1] < 12:
        r = Q(1, rnd.choice((100, 1000, 10000, 100000)))
        s_ = rnd.choice((1, 1, 0.2, 0.05))
        cx, cy = Q(rnd.randrange(-3300, 200), 10000) * Q(s_), Q(rnd.randrange(-400, 900), 10000) * Q(s_)
        box = (cx - r, cx + r, cy - r, cy + r)
        try:
            b = Piece.gain(P, cx, cy, *box, raw=True); g = P.G.at(P.G.val, qa(cx), qa(cy))
        except ValueError:
            continue
        for lam, t in M.items():
            for _ in range(2):
                u1, u2 = [mp.mpf(q.numerator) / q.denominator for q in (cx + r * Q(rnd.randrange(-100, 101), 100), cy + r * Q(rnd.randrange(-100, 101), 100))]
                G, D = t.D(t.l + u1, t.I0 + u2)
                if G is None:
                    continue
                tb = g[0] + g[1] * arb(str(u1 - mp.mpf(cx.numerator) / cx.denominator)) + g[2] * arb(str(u2 - mp.mpf(cy.numerator) / cy.denominator))
                ub = mp.mpf(b.upper().str(20, radius=False)); bc += D > ub + mp.mpf("1e-18")
                bc += G > mp.mpf(tb.upper().str(20, radius=False)) + mp.mpf("1e-18")
                tight = min(tight, ub - D)
                n[0] += 1
        n[1] += 1
    if stage == 3:
        print("containment: points", n[0], "cells", n[1], "bad =", bc, "smallest slack", mp.nstr(tight, 5)); bad += bc
        print("BAD" if bad else "OK"); return bad
    # 4
    # with alpha 0.01 too large the true D is positive only within about 2e-4 of 0, so the square is made smaller there
    for name, r0, da in (("sanction 3% too small", Q(1, 500), 0), ("alpha 0.1 too large", Q(1, 500), "0.1"),
                         ("alpha 0.01 too large, small square", Q(1, 100000), "0.01")):
        P = Piece(v0, v0 + Q(1, 10**6), start_value(v0), r0, 5)
        if name[0] == "s":
            P.lp0c = P.lp0c + arb("0.03")
        else:                                       # keep z = B/p(0); only alpha is wrong, so grad D(0) != 0
            al = P.root[0] + arb(da); P.Mc = Model(P.vc, al, P.root[1])
            P.MV = Model(P.V, P.Va + arb(da), P.Vk)
            X, Y = P.Mc.XY(arb(0), arb(0)); P.b0 = Base(X, Y); P.lp0c = P.b0.log_phi(X, Y)
        try:
            P.cells(); ok = False
        except c.Fail as e:
            ok = True
        print("negative control,", name, ": rejected =", ok); bad += not ok
    print("BAD" if bad else "OK")
    return bad


if __name__ == "__main__":
    sys.exit(1 if main(int(sys.argv[1]), sys.argv[2], int(sys.argv[3])) else 0)
