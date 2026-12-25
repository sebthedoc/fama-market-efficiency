#!/usr/bin/env python3
"""Second program for Certificate 8.25 (see STATEMENT.md for the formulation and the notation).

Ball arithmetic with outward rounding throughout: Arb (FLINT) through python-flint. Floating point is used only
to choose points and cell sizes; every inequality that counts is decided by balls.

    cert825_second.py --lo 9/50 --hi 181/1000 --out part.jsonl     (resumable)
"""
import argparse, json, math, os, sys, time
from fractions import Fraction as Q
import flint
from flint import arb, acb, ctx

ctx.prec = 80
PI = arb.pi()


def qa(q):
    return arb(q.numerator) / arb(q.denominator)


def hull(lo, hi):                                  # ball containing [lo, hi] (rationals)
    return qa((lo + hi) / 2) + arb(0, 1) * qa((hi - lo) / 2)


a, k, f, tau2 = qa(Q(3, 10)), qa(Q(1, 20)), qa(Q(1, 5)), qa(Q(1, 100))
T = hull(Q(750667866457336, 10**14) - Q(5, 10**15), Q(750667866457336, 10**14) + Q(5, 10**15))
THETA = k * T + f


class Du:
    """value and derivative with respect to one parameter, both balls"""
    __slots__ = ("x", "d")

    def __init__(s, x, d=0):
        s.x, s.d = arb(x), arb(d)

    @staticmethod
    def of(o):
        return o if isinstance(o, Du) else Du(o)

    def __add__(s, o): o = Du.of(o); return Du(s.x + o.x, s.d + o.d)
    __radd__ = __add__
    def __neg__(s): return Du(-s.x, -s.d)
    def __sub__(s, o): o = Du.of(o); return Du(s.x - o.x, s.d - o.d)
    def __rsub__(s, o): return Du.of(o) - s
    def __mul__(s, o): o = Du.of(o); return Du(s.x * o.x, s.d * o.x + s.x * o.d)
    __rmul__ = __mul__
    def __truediv__(s, o): o = Du.of(o); q = s.x / o.x; return Du(q, (s.d - q * o.d) / o.x)
    def __rtruediv__(s, o): return Du.of(o) / s
    def sqrt(s): r = s.x.sqrt(); return Du(r, s.d / (2 * r))
    def exp(s): e = s.x.exp(); return Du(e, e * s.d)


def sq(x):
    return Du(x.x * x.x, 2 * x.x * x.d) if isinstance(x, Du) else x * x          # not x ** 2: Arb's power returns nan for a ball centred at 0


# ---------------------------------------------------------------- the probability p = phi(X, Y)
# S = (X+Y)/2, k_n = e^S K_n(S), psi = e^X phi (slowly varying). Then
#   phi_X/phi = -A1, A1 = sqrt(Y/X) (k0+k1)/(2 Pi psi);   phi_Y/phi = A2, A2 = sqrt(X/Y) (k1-k0)/(2 Pi psi);
#   phi_XX/phi = A1 (1 + 1/(2X) + e),  phi_XY/phi = A1 (e - 1/(2Y)),  e = k1/(2 S (k0+k1)),
#   phi_YY/phi = A2 (1 - 1/(2Y)) - sqrt(X/Y) k1/(4 Pi psi S).
def bes(S):
    """k0, k1 on a ball: e^S K_n(S) decreases in S (it is a mixture of exp(-S (cosh t - 1)))"""
    lo, hi = S.lower(), S.upper()
    if not lo > 0:
        raise ValueError("S")
    return [hi.bessel_k(n, scaled=True).union(lo.bessel_k(n, scaled=True)) for n in (0, 1)]


def phi_scaled(X, Y, tol=60):
    """psi = e^X phi = (1/Pi) int_R exp(-X r^2) / ((1+r^2) sqrt(1+(X/Y)(1+r^2))) dr at (almost) exact X, Y > 0:
    Arb's rigorous integration on [0,U] and an explicit tail"""
    U = 1
    while float((X * U * U).mid()) < 0.7 * tol + 6:
        U += 1
    cX, cc = acb(X), acb(X / Y)

    def F(r, analytic):
        q = r * r
        return (-cX * q).exp() / ((1 + q) * (1 + cc * (1 + q)).sqrt(analytic=analytic))
    I = acb.integral(F, 0, U, rel_tol=arb(2) ** (-tol), abs_tol=arb(2) ** (-tol - 30)).real
    tail = (-X * U * U).exp() / U                       # int_U^oo dr/(1+r^2) <= 1/U
    res = 2 * (I + tail * arb(0.5, 0.5)) / PI
    if not res > 0:
        raise ValueError("phi")
    return res


class Base:
    """psi and log phi at a point, extended to boxes by the mean value theorem"""

    def __init__(s, X, Y):
        s.X, s.Y = X.mid(), Y.mid()
        s.psi = phi_scaled(s.X, s.Y)
        s.lp = s.psi.log() - s.X

    def on(s, X, Y):
        """dict of enclosures on the box spanned by (X, Y) and the base point"""
        X, Y = X.union(s.X), Y.union(s.Y)
        if not (X > 0 and Y > 0):
            raise ValueError("XY")
        S = (X + Y) / 2
        k0, k1 = bes(S)
        c1, c2 = (Y / X).sqrt() * (k0 + k1) / (2 * PI), (X / Y).sqrt() * (k1 - k0) / (2 * PI)
        dX, dY = X - s.X, Y - s.Y
        # psi_X = psi - c1, psi_Y = c2;  e = sup |psi - psi0| <= |dX| (psi0 + e + c1) + c2 |dY|
        ax, ay = abs(dX).upper(), abs(dY).upper()
        if not ax < 1:
            raise ValueError("box")
        e = ((ax * (s.psi + abs(c1)) + abs(c2) * ay) / (1 - ax)).upper()
        for _ in range(2):
            e = abs((s.psi + arb(0, e) - c1) * dX + c2 * dY).upper()
        psi = s.psi + arb(0, e)
        if not psi > 0:
            raise ValueError("psi")
        A1, A2 = c1 / psi, c2 / psi
        eps = k1 / (2 * S * (k0 + k1))
        return dict(A1=A1, A2=A2, XX=A1 * (1 + 1 / (2 * X) + eps), XY=A1 * (eps - 1 / (2 * Y)),
                    YY=A2 * (1 - 1 / (2 * Y)) - (X / Y).sqrt() * k1 / (4 * PI * psi * S))

    def log_phi(s, X, Y):
        g = s.on(X, Y)
        return s.lp - g["A1"] * (X - s.X) + g["A2"] * (Y - s.Y)


# ---------------------------------------------------------------- Gamma as a quotient of polynomials in u
def pmul(p, q):
    r = {}
    for (i, j), x in p.items():
        for (k_, l_), y in q.items():
            r[i + k_, j + l_] = r[i + k_, j + l_] + x * y if (i + k_, j + l_) in r else x * y
    return r


def plin(*terms):                                   # sum of c * polynomial
    r = {}
    for c, p in terms:
        for key, x in p.items():
            r[key] = r[key] + c * x if key in r else c * x
    return r


BIN = [[1, 0, 0, 0, 0], [1, 1, 0, 0, 0], [1, 2, 1, 0, 0], [1, 3, 3, 1, 0], [1, 4, 6, 4, 1]]


class Rat:
    """g'P^{-1}g = N/Dt with N = g' adj(P) g, Dt = det P; both are polynomials of degree <= 4 in u. The coefficients are
    enclosed for v in V by the mean value theorem; derv holds their v-derivatives on V."""

    def __init__(s, vc, V):
        def build(v):
            l = (1 - 2 * a * v).sqrt()
            d = 1 / v - a
            one = Du(1)
            L, I = {(0, 0): l, (1, 0): one}, {(0, 0): l / (2 * d), (0, 1): one}
            LL, LI, II = pmul(L, L), pmul(L, I), pmul(I, I)
            P11 = plin((1 / (2 * a), {(0, 0): one}), (-1 / (2 * a), LL))
            P12 = plin((1 / (a + d), P11), (-1 / (a + d), LI))
            P22 = plin((1 / d, P12), (-1 / (2 * d), II))
            Dt = plin((1, pmul(P11, P22)), (-1, pmul(P12, P12)))
            N = plin((1, pmul(LL, P22)), (-2, pmul(LI, P12)), (1, pmul(II, P11)))
            return P11, Dt, N, {(0, 0): l}
        A, B = build(Du(vc)), build(Du(V, 1))
        s.val = [{key: p[key].x + q[key].d * (V - vc) for key in p} for p, q in zip(A, B)]
        s.derv = [{key: q[key].d for key in q} for q in B]
        s.pt = [{key: p[key].x for key in p} for p in A]

    @staticmethod
    def shift(p, c1, c2):
        """Taylor coefficients at (c1, c2)"""
        x1, x2 = [arb(1)], [arb(1)]
        for _ in range(4):
            x1.append(x1[-1] * c1); x2.append(x2[-1] * c2)
        r = {}
        for (i, j), c in p.items():
            for k_ in range(i + 1):
                for l_ in range(j + 1):
                    t = c * (BIN[i][k_] * BIN[j][l_]) * x1[i - k_] * x2[j - l_]
                    r[k_, l_] = r[k_, l_] + t if (k_, l_) in r else t
        return r

    @staticmethod
    def jet(t, d1, d2):
        """value, gradient, second derivatives of a shifted polynomial on the box (d1, d2)"""
        x1, x2 = [arb(1)], [arb(1)]
        for _ in range(4):
            x1.append(x1[-1] * d1); x2.append(x2[-1] * d2)
        o = [arb(0)] * 6
        for (i, j), c in t.items():
            o[0] += c * x1[i] * x2[j]
            if i: o[1] += i * c * x1[i - 1] * x2[j]
            if j: o[2] += j * c * x1[i] * x2[j - 1]
            if i > 1: o[3] += i * (i - 1) * c * x1[i - 2] * x2[j]
            if i and j: o[4] += i * j * c * x1[i - 1] * x2[j - 1]
            if j > 1: o[5] += j * (j - 1) * c * x1[i] * x2[j - 2]
        return o

    def at(s, which, c1, c2, d1=None, d2=None):
        """Gamma and its derivatives (value, 1, 2, 11, 12, 22) at c, or on the box c + (d1, d2)"""
        z = arb(0)
        P, D, N, l = [s.jet(s.shift(p, c1, c2), z if d1 is None else d1, z if d2 is None else d2) for p in which]
        if not (P[0] > 0 and D[0] > 0):
            raise ValueError("A")
        E = N[0] / D[0]
        E1, E2 = (N[1] - E * D[1]) / D[0], (N[2] - E * D[2]) / D[0]
        H = ((N[3] - 2 * E1 * D[1] - E * D[3]) / D[0], (N[4] - E1 * D[2] - E2 * D[1] - E * D[4]) / D[0],
             (N[5] - 2 * E2 * D[2] - E * D[5]) / D[0])
        t2 = 2 * T
        return l[0] + c1 + (z if d1 is None else d1) - E / t2 - THETA, 1 - E1 / t2, -E2 / t2, tuple(-x / t2 for x in H)

    def dv(s, c1, c2):
        """v-derivative of Gamma at the point c for v in V"""
        z = arb(0)
        P, D, N, l = [s.jet(s.shift(p, c1, c2), z, z)[0] for p in s.val]
        _, Dv, Nv, lv = [s.jet(s.shift(p, c1, c2), z, z)[0] for p in s.derv]
        return lv - (Nv - N / D * Dv) / D / (2 * T)


# ---------------------------------------------------------------- the model at v
class Model:
    """All coefficients at v; v, al, ka are arb or Du."""

    def __init__(s, v, al, ka):
        s.l = l = (1 - 2 * a * v).sqrt()
        s.d = d = 1 / v - a
        s.I0 = l / (2 * d)
        s.s2 = tau2 + v - l * s.I0
        s.B = l - sq(l) / (2 * T * v) - THETA
        s.GL = GL = 1 - l / (2 * a * T * sq(v))
        s.n1 = 1 / (GL * (2 * a))                       # n = n1 u1 + n2 u2
        dal = al + l / (a * GL)                         # alpha - alpha0
        s.n2 = -(d / l) * dal
        s.y1, s.y2 = -(l / a), -2 * l                   # y = y1 u1 + y2 u2
        s.b2 = 1 / (sq(GL) * (2 * a)) + (d / (2 * sq(l))) * sq(dal)
        s.al, s.rho = al, 2 * ka + al / s.s2
        s.nu1, s.nu2 = 2 * s.n1 + al * s.y1 / s.s2, 2 * s.n2 + al * s.y2 / s.s2

    def xi(s, u1, u2):
        """w, nu, xi: xi > 0 solves w xi^2 + nu xi = 1. Then X = rho s2 xi/2 and Y = rho s2/(2 w xi)."""
        n = s.n1 * u1 + s.n2 * u2
        W = s.s2 + s.y1 * u1 + s.y2 * u2
        w = s.b2 * W - sq(n)
        if not (w.x if isinstance(w, Du) else w) > 0:
            raise ValueError("w")
        nu = 2 * n + s.al * W / s.s2
        x = 2 / (nu + (sq(nu) + 4 * w).sqrt())
        if not (x.x if isinstance(x, Du) else x) > 0:
            raise ValueError("xi")
        return n, w, nu, x

    def XY(s, u1, u2):
        n, w, nu, x = s.xi(u1, u2)
        c = s.rho * s.s2 / 2
        return c * x, c / (w * x)

    def lp_jet(s, u1, u2, c1, c2, base, second=True):
        """gradient of log p and second derivatives of p divided by p, on the box (u1,u2) with centre (c1,c2)"""
        n, w, nu, x = s.xi(u1, u2)

        def first(x):
            wi = (s.b2 * s.y1 - 2 * n * s.n1, s.b2 * s.y2 - 2 * n * s.n2)
            Q = 2 * w * x + nu
            return wi, Q, [-(wi[i] * x + nui) / Q for i, nui in enumerate((s.nu1, s.nu2))]      # xi_i/xi
        wi, Q, lx = first(x)
        xc = s.xi(c1, c2)[3]                                                       # sharper xi, mean value theorem
        x2 = xc + x * (lx[0] * (u1 - c1) + lx[1] * (u2 - c2))
        x = x.intersection(x2)
        wi, Q, lx = first(x)
        c = s.rho * s.s2 / 2
        X, Y = c * x, c / (w * x)
        g = base.on(X, Y)
        ly = [-wi[i] / w - lx[i] for i in (0, 1)]                                  # Y_i/Y
        X1, Y1 = [X * t for t in lx], [Y * t for t in ly]
        grad = [-g["A1"] * X1[i] + g["A2"] * Y1[i] for i in (0, 1)]
        if not second:
            return grad, None
        nn, nui, out = (s.n1, s.n2), (s.nu1, s.nu2), []
        for i, j in ((0, 0), (0, 1), (1, 1)):
            wij = -2 * nn[i] * nn[j]
            lxx = -(wij * x + 2 * x * (wi[i] * lx[j] + wi[j] * lx[i]) + nui[i] * lx[j] + nui[j] * lx[i]
                    + 2 * w * x * lx[i] * lx[j]) / Q                               # xi_ij/xi
            # Y = c/(w xi): Y_ij/Y = Y_i Y_j/Y^2 - (log w)_ij - (log xi)_ij
            lyy = ly[i] * ly[j] - (wij / w - wi[i] * wi[j] / (w * w)) - (lxx - lx[i] * lx[j])
            out.append(g["XX"] * X1[i] * X1[j] + g["XY"] * (X1[i] * Y1[j] + X1[j] * Y1[i]) + g["YY"] * Y1[i] * Y1[j]
                       - g["A1"] * X * lxx + g["A2"] * Y * lyy)
        return grad, out


# ---------------------------------------------------------------- calibration: zero gradient of D at u = 0
def F_cal(v, al, ka, base=None):
    """F_i = d_i log p(0) - (G_L, 0)_i / B = (z grad p - grad Gamma)(0) / B; Du arguments."""
    M = Model(v, al, ka)
    if not (M.rho.x > 0 and M.B.x > 0):
        raise ValueError("rho")
    zero = Du(0)
    n, w, nu, x = M.xi(zero, zero)
    X, Y = M.XY(zero, zero)
    if base is None:
        base = Base(X.x, Y.x)
    g = base.on(X.x, Y.x)
    A1, A2 = g["A1"], g["A2"]
    A1 = Du(A1, (A1 * A1 - g["XX"]) * X.d - (g["XY"] + A1 * A2) * Y.d)
    A2 = Du(A2, (g["XY"] + A1.x * A2) * X.d + (g["YY"] - A2 * A2) * Y.d)
    Qd, out = 2 * w * x + nu, []
    for yi, nui, gi in ((M.y1, M.nu1, M.GL), (M.y2, M.nu2, Du(0))):
        lx = -(M.b2 * yi * x + nui) / Qd
        ly = -(yi / M.s2) - lx
        out.append(A2 * Y * ly - A1 * X * lx - gi / M.B)
    return out[0], out[1], base


def jac(v, al, ka, base=None):
    A1, A2, base = F_cal(Du(v), Du(al, 1), Du(ka), base)
    B1, B2, _ = F_cal(Du(v), Du(al), Du(ka, 1), base)
    return A1.x, A2.x, A1.d, B1.d, A2.d, B2.d, base


def solve2(J11, J12, J21, J22, r1, r2):
    det = J11 * J22 - J12 * J21
    if not (det > 0 or det < 0):
        raise ValueError("det J")
    return (J22 * r1 - J12 * r2) / det, (J11 * r2 - J21 * r1) / det


def newton_float(v, x):
    """approximate root at the point v (no claim)"""
    al, ka = arb(x[0]), arb(x[1])
    for _ in range(40):
        F1, F2, *J, _ = jac(v, al, ka)
        s1, s2 = solve2(*J, F1, F2)
        al, ka = (al - s1).mid(), (ka - s2).mid()
        if abs(float(s1)) < 1e-17 and abs(float(s2)) < 1e-15:
            break
    return al, ka


def calibrate(vc, V, x0):
    """balls (al, ka) that for every v in V contain exactly one root, tight balls at vc, and (al', ka') on V.
    Interval Newton: N(X) = xc - J(X,v)^{-1} F(xc,v) in the interior of X for all v in V."""
    ac, kc = newton_float(vc, x0)

    def enclose(v, ra, rk):
        for _ in range(60):
            Xa, Xk = arb(ac, ra), arb(kc, rk)
            *_, J11, J12, J21, J22, _b = jac(v, Xa, Xk)
            # F(xc, v) by the mean value theorem in v
            C1, C2, b = F_cal(Du(vc), Du(ac), Du(kc))
            G1, G2, _ = F_cal(Du(v, 1), Du(ac), Du(kc), b)
            r1, r2 = C1.x + G1.d * (v - vc), C2.x + G2.d * (v - vc)
            s1, s2 = solve2(J11, J12, J21, J22, r1, r2)
            Na, Nk = ac - s1, kc - s2
            if Xa.contains_interior(Na) and Xk.contains_interior(Nk):
                return Na, Nk
            ra = 1.3 * float(abs(Na - ac).upper()) + 1e-20
            rk = 1.3 * float(abs(Nk - kc).upper()) + 1e-18
        raise ValueError("newton")
    w = float((V - vc).rad()) if hasattr((V - vc), "rad") else 0.0
    ta, tk = enclose(vc, 1e-14, 1e-12)
    Va, Vk = enclose(V, 3 * w + 1e-14, 1500 * w + 1e-12)
    *_, J11, J12, J21, J22, b = jac(V, Va, Vk)
    G1, G2, _ = F_cal(Du(V, 1), Du(Va), Du(Vk), b)
    d1, d2 = solve2(J11, J12, J21, J22, G1.d, G2.d)
    return ta, tk, Va, Vk, -d1, -d2


# ---------------------------------------------------------------- one v-piece
W = (Q(-19, 50), Q(3, 100), Q(-7, 100), Q(3, 25))        # rectangle in u


class Fail(Exception):
    pass


def ub(x):
    return math.nextafter(float(x.upper()), math.inf)          # rounded up


class Piece:
    def __init__(s, lo, hi, x0, r0, max_depth):
        s.lo, s.hi, s.max_depth = lo, hi, max_depth
        s.vc, s.V = qa((lo + hi) / 2), hull(lo, hi)
        ta, tk, Va, Vk, da, dk = calibrate(s.vc, s.V, x0)
        s.root = (ta, tk)
        s.Va, s.Vk = Va, Vk
        s.Mc = Model(s.vc, ta, tk)
        s.MV = Model(s.V, Va, Vk)
        s.MD = Model(Du(s.V, 1), Du(Va, da), Du(Vk, dk))
        if not (s.MV.B > 0 and s.MV.GL < 0 and s.MV.rho > 0 and s.MV.l / s.V < T):
            raise Fail("assumption")
        s.G = Rat(s.vc, s.V)
        zero = arb(0)
        X, Y = s.Mc.XY(zero, zero)
        s.b0 = Base(X, Y)
        s.lp0c = s.b0.log_phi(X, Y)
        X, Y = s.MD.XY(Du(0), Du(0))
        g = s.b0.on(X.x, Y.x)
        s.dlp0 = g["A2"] * Y.d - g["A1"] * X.d                # d/dv log p(0)
        s.zV = s.MV.B / (s.lp0c + s.dlp0 * (s.V - s.vc)).exp()
        s.r0 = r0
        s.n = dict(hess=0, profit=0, gain=0, side=0)
        s.max_gain = -1e9          # largest upper bound of D on cells excluded by the bound of D itself
        s.max_eig = -1e9           # largest upper bound of the larger eigenvalue of the Hessian on the square

    def center(s, a1, a2):
        """at u = (a1,a2): base point, log(p/p(0)) at vc, and its v-derivative on V"""
        X, Y = s.Mc.XY(a1, a2)
        b = Base(X, Y)
        Lc = b.log_phi(X, Y) - s.lp0c
        X, Y = s.MD.XY(a1, a2)
        g = b.on(X.x, Y.x)
        return b, Lc, g["A2"] * Y.d - g["A1"] * X.d - s.dlp0

    # Hessian on the square |u_i| <= r0
    def square(s):
        r = s.r0
        st = [(-r, r, -r, r, 0)]
        while st:
            x0, x1, y0, y1, dep = st.pop()
            U1, U2 = hull(x0, x1), hull(y0, y1)
            ok = False
            try:
                a1, a2 = qa((x0 + x1) / 2), qa((y0 + y1) / 2)
                *_, g = s.G.at(s.G.val, a1, a2, hull((x0 - x1) / 2, (x1 - x0) / 2), hull((y0 - y1) / 2, (y1 - y0) / 2))
                b, Lc, Lv = s.center(a1, a2)
                gr, p = s.MV.lp_jet(U1, U2, a1, a2, b)
                R = (Lc + Lv * (s.V - s.vc) + gr[0] * (U1 - a1) + gr[1] * (U2 - a2)).exp()     # p/p(0)
                zp = s.MV.B * R
                H = [g[i] - zp * p[i] for i in range(3)]
                det = H[0] * H[2] - H[1] * H[1]
                ok = H[0] < 0 and H[2] < 0 and det > 0
            except ValueError:
                pass
            if ok:
                s.n["hess"] += 1
                # larger eigenvalue = det/smaller <= -det/|trace|
                s.max_eig = max(s.max_eig, ub(det / (H[0] + H[2])))
                continue
            if dep >= s.max_depth:
                raise Fail("hess")
            xm, ym = (x0 + x1) / 2, (y0 + y1) / 2
            st += [(x0, xm, y0, ym, dep + 1), (xm, x1, y0, ym, dep + 1),
                   (x0, xm, ym, y1, dep + 1), (xm, x1, ym, y1, dep + 1)]

    def scales(s, cx, cy):
        """factors t for which t c may lie in A (floating point, choice of points only)"""
        def inA(t):
            P11, det = [s.G.jet(s.G.shift(p, arb(float(cx) * t), arb(float(cy) * t)), arb(0), arb(0))[0]
                        for p in s.G.pt[:2]]
            return P11 > 0 and det > 0
        lo, hi = 0.0, 1.0
        if inA(1.0):
            yield Q(1)
            lo = 1.0
        while hi - lo > 1e-6:
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if inA(mid) else (lo, mid)
        for q in (Q(1, 512), Q(1, 64), Q(1, 16), Q(1, 6), Q(1, 3)):
            yield Q(round(lo * 2**20), 2**20) * (1 - q)

    def tangent(s, cx, cy, x0, x1, y0, y1):
        """upper bound of Gamma on the cell (cap A), for all v in V, from tangent planes at points on [0,c]"""
        for t in s.scales(cx, cy):
            px, py = cx * t, cy * t
            a1, a2 = qa(px), qa(py)
            try:
                g, g1, g2, _ = s.G.at(s.G.val, a1, a2)
            except ValueError:
                continue
            b = g + g1 * (hull(x0, x1) - a1) + g2 * (hull(y0, y1) - a2)
            if b < 0:
                return True
        return False

    def gain(s, cx, cy, x0, x1, y0, y1, raw=False):
        """upper bound of D on the cell (cap A) for all v in V"""
        a1, a2 = qa(cx), qa(cy)
        _, g1, g2, _ = s.G.at(s.G.val, a1, a2)
        U1, U2 = hull(x0, x1), hull(y0, y1)
        bp, Lc, Lv = s.center(a1, a2)
        (q1, q2), _ = s.MV.lp_jet(U1, U2, a1, a2, bp, second=False)
        dv = s.V - s.vc
        LV = Lc + Lv * dv
        zp = s.MV.B * (LV + q1 * (U1 - a1) + q2 * (U2 - a2)).exp()                 # z p on the cell
        slope = (g1 - zp * q1) * (U1 - a1) + (g2 - zp * q2) * (U2 - a2)
        Dc = s.G.at(s.G.pt, a1, a2)[0] - s.Mc.B * Lc.exp()
        RV = LV.exp()
        Dv = s.G.dv(a1, a2) - s.MD.B.d * RV - s.MD.B.x * RV * Lv
        b = Dc + Dv * dv + slope
        return b if raw or b < 0 else None

    def cells(s):
        r = s.r0
        X0, X1, Y0, Y1 = W
        st = []
        for x0, x1, y0, y1 in ((X0, -r, Y0, Y1), (r, X1, Y0, Y1), (-r, r, Y0, -r), (-r, r, r, Y1)):
            st.append((x0, x1, y0, y1, 0))
        while st:
            x0, x1, y0, y1, dep = st.pop()
            cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
            if s.tangent(cx, cy, x0, x1, y0, y1):
                s.n["profit"] += 1
                continue
            if max(x1 - x0, y1 - y0) < Q(1, 20):
                try:
                    b = s.gain(cx, cy, x0, x1, y0, y1)
                except ValueError:
                    b = None
                if b is not None:
                    s.n["gain"] += 1
                    s.max_gain = max(s.max_gain, ub(b))
                    continue
            if dep >= 2 * s.max_depth + 8:
                raise Fail("cell %s %s" % (float(cx), float(cy)))
            if x1 - x0 >= y1 - y0:
                st += [(x0, cx, y0, y1, dep + 1), (cx, x1, y0, y1, dep + 1)]
            else:
                st += [(x0, x1, y0, cy, dep + 1), (x0, x1, cy, y1, dep + 1)]

    def sides(s):
        """Gamma < 0 on the boundary of W (cap A)"""
        X0, X1, Y0, Y1 = W
        st = [(X0, X0, Y0, Y1), (X1, X1, Y0, Y1), (X0, X1, Y0, Y0), (X0, X1, Y1, Y1)]
        while st:
            x0, x1, y0, y1 = st.pop()
            cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
            if s.tangent(cx, cy, x0, x1, y0, y1):
                s.n["side"] += 1
                continue
            if max(x1 - x0, y1 - y0) < Q(1, 10**5):
                raise Fail("side")
            if x1 > x0:
                st += [(x0, cx, y0, y1), (cx, x1, y0, y1)]
            else:
                st += [(x0, x1, y0, cy), (x0, x1, cy, y1)]

    def run(s):
        s.square(); s.sides(); s.cells()


def start_value(v):
    """starting point for Newton by continuation from v = 0.18 (no claim)"""
    x, w = (arb("0.0709"), arb("22.64")), Q(9, 50)
    x = newton_float(qa(w), x)
    while w < v:
        w = min(v, w + Q(1, 1000))
        x = newton_float(qa(w), x)
    return x


def rnd(x):
    return x.str(12)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lo", type=Q, required=True); ap.add_argument("--hi", type=Q, required=True)
    ap.add_argument("--width", type=Q, default=Q(1, 40000))
    ap.add_argument("--r0", type=Q, default=Q(1, 500)); ap.add_argument("--depth", type=int, default=7)
    ap.add_argument("--out", required=True)
    g = ap.parse_args()
    done = g.lo
    if os.path.exists(g.out):                       # resume after the last complete line
        good = []
        for line in open(g.out):
            try:
                rec = json.loads(line)
            except ValueError:
                break
            if Q(rec["v_lo"]) != done:
                break
            good.append(line); done = Q(rec["v_hi"])
        with open(g.out, "w") as fh:
            fh.writelines(good)
    x = start_value(min(done + g.width / 2, g.hi))
    width = g.width
    with open(g.out, "a") as fh:
        while done < g.hi:
            hi = min(done + width, g.hi)
            t = time.process_time()
            try:
                P = Piece(done, hi, x, g.r0, g.depth)
                P.run()
            except (Fail, ValueError) as e:
                print("split", done, hi, e, round(time.process_time() - t, 1), file=sys.stderr, flush=True)
                width = (hi - done) / 2
                if width < Q(1, 10**8):
                    print("UNDECIDED at", done, file=sys.stderr)
                    sys.exit(1)
                continue
            rec = dict(v_lo=str(done), v_hi=str(hi), alpha=rnd(P.Va), kappa=rnd(P.Vk),
                       alpha_mid=rnd(P.root[0]), kappa_mid=rnd(P.root[1]), z_mid=rnd(P.Mc.B / P.lp0c.exp()), z=rnd(P.zV),
                       rho=rnd(P.MV.rho), square=str(g.r0), hess_cells=P.n["hess"], max_hess_eig=P.max_eig,
                       side_cells=P.n["side"], profit_cells=P.n["profit"], gain_cells=P.n["gain"],
                       max_D=P.max_gain, open=0, cpu_s=round(time.process_time() - t, 2))
            fh.write(json.dumps(rec) + "\n"); fh.flush()
            x, done = P.root, hi
            width = min(g.width, 2 * width)
    print("DONE", g.lo, g.hi)


if __name__ == "__main__":
    main()
