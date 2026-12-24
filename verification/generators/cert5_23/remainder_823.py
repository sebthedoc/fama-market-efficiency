#!/usr/bin/env python3
"""
remainder_823.py: the final bound of Certificate 8.23 in outward-rounded interval arithmetic (mpmath.iv, 80 digits).

Evaluates the constants of the theorem that concludes the reduction behind Certificate 8.23 on 20 cells that cover 1.5e-13 <= eps <= 2.5e-13, with p = 8:
  (UB(eps)-UB(0))/eps <= (7/13) sbar + C (R1+R2+R3+J1+J1'+J2+rho/eps) + eps C_J + T varkappa/(2 eps).
sbar is the upper end of the third interval returned by slope() of verify_slope_823.py, which this program runs. No stored
record enters. The constants are derived in the book; this program evaluates them and does not prove them.
Usage: python3 remainder_823.py --slope-program PATH/verify_slope_823.py [--base-dir PATH/upstream] [--out FILE]
       --remainder-only skips the slope program, prints the remainder and always ends with exit code 1.
Exit code 0 only if every check holds.
"""
import sys
sys.dont_write_bytecode = True
if not __debug__:
    sys.exit("Run without -O: this program checks its results with assert.")
import argparse, importlib.util, json, os, time
import mpmath as mp

iv = mp.iv
PRINTED_QUOTIENT = "-2.20e-4"                    # printed upper end of (UB(eps)-UB(0))/eps on the band
PRINTED_INCREMENT = "-4.4e-17"                   # printed bound for UB(2e-13)-UB(0)
CELLS, POW = 20, 8


def q(s):                                        # decimal string or integer to an enclosing interval
    return iv.mpf(str(s))


def hi(x):
    return mp.mpf(x.b)


def lo(x):
    return mp.mpf(x.a)


def frac(m, n):
    return iv.mpf(m) / iv.mpf(n)


def powr(x, m, n):                               # x^(m/n) for x > 0
    assert lo(x) > 0
    return iv.exp(frac(m, n) * iv.log(x))


def sq(x):
    y = abs(x)
    return y * y


def mul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), iv.mpf(0)) for j in range(len(B[0]))] for i in range(len(A))]


def tr(A):
    return [list(r) for r in zip(*A)]


def add(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def scal(s, A):
    return [[s * x for x in r] for r in A]


def zero(n):
    return [[iv.mpf(0)] * n for _ in range(n)]


def fro(A):
    return iv.sqrt(sum((sq(x) for r in A for x in r), iv.mpf(0)))


def inv3(M):
    c = [[M[(i + 1) % 3][(j + 1) % 3] * M[(i + 2) % 3][(j + 2) % 3] - M[(i + 1) % 3][(j + 2) % 3] * M[(i + 2) % 3][(j + 1) % 3]
          for j in range(3)] for i in range(3)]
    det = sum((M[0][j] * c[0][j] for j in range(3)), iv.mpf(0))
    assert not (lo(det) <= 0 <= hi(det)), "singular matrix"
    return [[c[j][i] / det for j in range(3)] for i in range(3)]


def gam(n):                                      # L^n norm of N(0,1), n even
    assert n % 2 == 0
    f = 1
    for k in range(1, n, 2):
        f *= k
    return iv.exp(iv.log(iv.mpf(f)) / n)


def cq(n):
    return iv.sqrt(frac(n * (n - 1), 2))


class Model:
    """Everything that does not depend on eps."""

    def __init__(s):
        a, s.T, s.C, v, tau2 = q("0.3"), iv.mpf(["7.50667866457335", "7.50667866457336"]), q("0.05"), q("0.22"), q("0.01")
        g1, g2 = q("2.049553"), q("4.391544")
        c = [q("2.043184"), q("-0.114606"), q("0.144133")]
        s.a = a
        # P = Y X^{-1}: the stable eigenvectors of the Hamiltonian matrix. The rates lambda are the positive zeros of h.
        n = lambda r: c[0] * (r + g1) * (r + g2) + c[1] * g1 * (r + g2) + c[2] * g2 * (r + g1)
        h = lambda r: (a * a - r * r) * (g1 * g1 - r * r) * (g2 * g2 - r * r) + n(r) * n(-r)
        grid = [mp.mpf(j) / 50 for j in range(1, 501)]
        val = [h(iv.mpf(x)) for x in grid]
        rates = []
        for x0, x1, f0, f1 in zip(grid, grid[1:], val, val[1:]):
            if (hi(f0) < 0 < lo(f1)) or (hi(f1) < 0 < lo(f0)):
                r = mp.findroot(lambda x: mp.mpf(iv.mpf(h(iv.mpf(x))).mid), (x0, x1), solver="anderson", tol=mp.mpf(10) ** -140)
                w = mp.mpf(10) ** -65
                f0, f1 = h(iv.mpf(r - w)), h(iv.mpf(r + w))
                assert (hi(f0) < 0 < lo(f1)) or (hi(f1) < 0 < lo(f0)), "root not enclosed"
                rates.append(iv.mpf([r - w, r + w]))
        assert len(rates) == 3, "three real rates expected"          # h has degree 3 in r^2: these are all
        s.lam = lam = rates
        F = [[-a, q(0), q(0)], [g1, -g1, q(0)], [g2, q(0), -g2]]
        X, Y = zero(3), zero(3)
        for i, r in enumerate(lam):                                  # eigenvalue -r, normalised by c'y = 1
            z = -r
            # x = -(z-F')^{-1} c ; F' upper triangular in the first row only
            x1, x2 = -c[1] / (z + g1), -c[2] / (z + g2)
            x0 = (-c[0] + g1 * x1 + g2 * x2) / (z + a)
            # y = -(z+F)^{-1} e1 x0
            y0 = -x0 / (z - a)
            y1, y2 = -g1 * y0 / (z - g1), -g2 * y0 / (z - g2)
            one = c[0] * y0 + c[1] * y1 + c[2] * y2
            assert lo(one) <= 1 <= hi(one) and hi(one) - lo(one) < mp.mpf("1e-50")
            for j, (xx, yy) in enumerate(((x0, y0), (x1, y1), (x2, y2))):
                X[j][i], Y[j][i] = xx, yy
        Xi = inv3(X)
        P = mul(Y, Xi)
        s.P = P = [[(P[i][j] + P[j][i]) / 2 for j in range(3)] for i in range(3)]
        L = mul(P, [[x] for x in c])
        A = add(F, mul(L, [c]), -1)
        ric = add(add(add(mul(F, P), mul(P, tr(F))), mul(L, tr(L)), -1), [[iv.mpf(int(i == j == 0)) for j in range(3)] for i in range(3)])
        assert all(lo(x) <= 0 <= hi(x) and hi(x) - lo(x) < mp.mpf("1e-50") for r in ric for x in r), "Riccati equation"
        # A' X = -X diag(lam): spectral projectors of A
        s.Em = Em = [[[Xi[i][j] * X[k][i] for k in range(3)] for j in range(3)] for i in range(3)]
        back = zero(3)
        for r, E in zip(lam, Em):
            back = add(back, scal(-r, E))
        assert all(lo(x) <= 0 <= hi(x) and hi(x) - lo(x) < mp.mpf("1e-50") for r in add(back, A, -1) for x in r), "spectral form of A"
        s.c = c
        cr = [c]
        s.u0, s.uc = P[0][0], mul(mul(cr, P), tr(cr))[0][0]
        s.trP = P[0][0] + P[1][1] + P[2][2]
        u0 = s.u0
        # the function phi: R^2 = 9 u0/4, so alpha = (13/9)^{-3/2}
        s.al = powr(frac(9, 13), 3, 2)
        s.psi = frac(3, 2) * iv.sqrt(u0) * iv.exp(-frac(1, 2))
        s.lip = 2 * iv.exp(-frac(3, 2)) + s.al
        gee = [mul(mul(cr, E), L)[0][0] for E in Em]
        gx = [mul(mul(cr, E), [[P[i][0]] for i in range(3)])[0][0] for E in Em]
        s.Kee1 = sum((abs(g) / r for g, r in zip(gee, lam)), iv.mpf(0))
        kk = lambda t: sum((gx[i] * gx[j] * iv.exp(-(lam[i] + lam[j]) * t) / (lam[i] + lam[j]) for i in range(3) for j in range(3)), iv.mpf(0))
        s.Kx2 = iv.sqrt(kk(iv.mpf(0)))
        lv, dv = iv.sqrt(1 - 2 * a * v), 1 / v - a
        L0 = L[0][0]
        nx, nv = L0 * L0 / (2 * a) + kk(iv.mpf(0)), lv * lv / (2 * a) + lv * lv / (2 * dv)
        cross = L0 * lv / (2 * a) + lv * sum((g / (r + dv) for g, r in zip(gx, lam)), iv.mpf(0))
        B = 1 / (2 * a) + tau2
        s.Vx, s.Vv, s.VD = Vx, Vv, VD = B - nx, B - nv, nx + nv - 2 * cross
        assert lo(Vx - Vv) > 0 and lo(Vv) > 0 and lo(VD) > 0
        s.Kv, s.Ku = lv / a + lv / dv, L0 / a + sum((abs(g) / r for g, r in zip(gx, lam)), iv.mpf(0))
        s.KD = s.Kv + s.Ku
        gap, lg = Vx - Vv, iv.log(Vx / Vv)
        s.l1 = (Vv + iv.sqrt(Vx * Vv)) / gap
        s.l2 = iv.sqrt(Vx * Vv) / (gap * iv.sqrt(gap * lg))
        a0, D0 = gap / (2 * Vx * Vv), lg / 2
        eta1 = min(lo(frac(1, 3)), lo(D0 / 4))
        s.Cl = iv.mpf(max(hi(1 / iv.mpf(eta1)), hi(6 / (iv.sqrt(2 * iv.pi * Vx * a0) * (iv.sqrt(D0) + iv.sqrt(D0 / 2))))))
        # forgetting over an off phase of length 34
        s.E34 = E = zero(3)
        W0, W34 = zero(3), zero(3)
        cc = mul(tr(cr), cr)
        for i in range(3):
            E = add(E, scal(iv.exp(-34 * lam[i]), Em[i]))
            for j in range(3):
                W0 = add(W0, scal(1 / (lam[i] + lam[j]), mul(mul(tr(Em[i]), cc), Em[j])))
                W34 = add(W34, scal((1 - iv.exp(-34 * (lam[i] + lam[j]))) / (lam[i] + lam[j]), mul(mul(tr(Em[i]), cc), Em[j])))
        assert hi(fro(mul(P, W34))) < lo(q("0.56")), "norm of P W_34"
        Pi = inv3(P)
        Ki = inv3(add(add(Pi, W0, -1), mul(mul(tr(E), W0), E)))
        s.Phi = mul(mul(E, Ki), Pi)
        Pd = add(P, mul(mul(E, Ki), tr(E)), -1)
        # lower bound of the smallest eigenvalue: Pd - m I is positive definite
        m = mp.mpf("0.00369")
        S = [[Pd[i][j] - (iv.mpf(m) if i == j else 0) for j in range(3)] for i in range(3)]
        d2 = S[0][0] * S[1][1] - S[0][1] * S[1][0]
        d3 = S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1]) - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0]) + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0])
        assert lo(S[0][0]) > 0 and lo(d2) > 0 and lo(d3) > 0, "eigenvalue bound"
        s.lmin = iv.mpf(m)
        nEL = [fro(mul(E_, L)) for E_ in Em]
        s.Lam1 = sum((x / r for x, r in zip(nEL, lam)), iv.mpf(0))
        s.Lam2 = sum((nEL[i] * fro(Em[j]) / (lam[i] + lam[j]) for i in range(3) for j in range(3)), iv.mpf(0))
        s.nc = iv.sqrt(sum((x * x for x in c), iv.mpf(0)))
        # the rounded numbers in rho of the lemma that bounds it
        s.l0 = iv.mpf(min(lo(r) for r in lam))
        for x, y in ((iv.sqrt(u0), "0.7"), (iv.sqrt(1 / (2 * a)), "1.3"), (lv / iv.sqrt(2 * a), "1.3")):
            assert hi(x) < lo(q(y))
        assert hi(L0) < 1
        t = iv.mpf(78)
        tx, tv = kk(t), lv * lv * iv.exp(-2 * dv * t) / (2 * dv)
        tails = sum((2 * iv.sqrt(x / V) + 2 * x / V for x, V in ((tx, Vx), (tv, Vv))), iv.mpf(0))
        assert hi(tails) < lo(50 * iv.exp(-t * s.l0)), "tails beyond b"

    def f(s, n):
        return s.psi + s.al * iv.sqrt(s.u0) * gam(n)


def remainder(M, ep, p=POW):
    """The terms of the concluding theorem divided by eps, on a cell ep. Each value is an enclosure of the printed formula."""
    T1, one = 176, iv.mpf(1)
    top = 64
    assert p == 8 and 4 * p <= top                                   # largest exponent used below: 64
    lam = 3 * iv.mpf(top) ** 2 * ep * ep
    z = 4 * lam * T1 * M.al ** 2 * M.u0
    assert hi(z) < 1, "moment bound"
    d = iv.exp(lam * T1 * M.psi ** 2) * powr(1 / (1 - z), 1, 4)
    s0, sc = iv.sqrt(M.u0), iv.sqrt(M.uc)
    X = lambda n: cq(n) * iv.sqrt(iv.mpf(T1)) * d * M.f(2 * n)
    Y = lambda n: cq(n) * iv.sqrt(iv.mpf(T1)) * X(2 * n) * M.f(2 * n)
    Dl = lambda n: sc * gam(2 * n) * Y(2 * n) + d * sc * gam(4 * n) * X(4 * n) ** 2 + d * M.f(2 * n) * X(4 * n)
    G = lambda n: M.Kee1 * M.f(n) + gam(n) * M.lip * M.Kx2 + ep * Dl(n)
    lk = M.l1 * M.KD + M.Kv
    R1 = ep * Y(2) / 2
    R2 = powr(ep * 2 * G(2) * lk / iv.sqrt(2 * iv.pi * M.Vx), 3, 4) * X(4)
    R3 = ep * G(2) ** 2 * (q("0.242") * lk ** 2 / M.Vx + q("0.4") * M.l2 * M.KD ** 2 / iv.sqrt(M.Vx)) + q("0.8") * ep * Dl(2) * lk / iv.sqrt(M.Vx)
    cp = powr(frac(2, p - 1), p - 1, p + 1) + powr(frac(p - 1, 2), 2, p + 1)
    # (K eps)^{2p/(p+1)}/eps = K^{2p/(p+1)} eps^{(p-1)/(p+1)}
    e1 = powr(ep, p - 1, p + 1)
    J1 = cp * powr(2 * M.Cl, p - 1, p + 1) * powr(2 * d * X(2 * p), 2 * p, p + 1) * e1
    t8 = M.Ku * G(8) * d / iv.sqrt(M.Vx)
    J1b = 2 * d * X(4) * (10 ** 4 * ep * ep * t8 ** 2 + iv.exp(iv.mpf(-900)))
    Kp = iv.exp(frac(p - 1, 32)) * (gam(p) + frac(p - 1, 4))
    J2 = cp * powr(M.Cl, p - 1, p + 1) * powr(Kp * t8, 2 * p, p + 1) * e1 + 512 * ep ** 3 * t8 ** 4
    # moments of E under the true law: ||E - G||_n <= eps Lam1 f_n/(1 - eps Lam1 alpha)
    r = 1 - ep * M.Lam1 * M.lip
    assert lo(r) > 0
    up = lambda n: ep * M.Lam1 * M.f(n) / r
    supE = iv.sqrt(M.trP) + up(2)
    E1 = lambda n: s0 * gam(n) + up(n)
    U8 = (sc + ep * M.al * s0) * gam(8) + ep * M.psi + (M.nc + ep * M.lip) * up(8)
    tau0 = 2 * supE * fro(M.Phi) / iv.sqrt(2 * iv.pi * M.lmin)
    rho = (4 * tau0 + 10 * iv.exp(-156 * M.a) / iv.sqrt(2 * iv.pi * M.Vv) + 50 * iv.exp(-78 * M.l0) + 2 * tau0
           + 4 * powr(tau0, 7, 8) * M.Kv * U8 / iv.sqrt(2 * iv.pi * M.Vv))
    # last term
    f2 = M.psi + M.al * E1(2)
    th = M.Lam1 * f2 / r
    qb = th * (M.lip * supE + f2)
    k1 = d * s0 * gam(8) * X(4)
    CJ = (2 * M.nc * M.Lam2 + 1) * qb + (2 * M.nc ** 2 * M.Lam2 * qb + 2 * M.nc * qb + f2 ** 2) / (2 * M.T) + M.T / 2 * k1 ** 2
    vk = 20 * ep * k1 * iv.sqrt(tau0) + 20 * powr(tau0, 7, 8) * E1(8) + powr(tau0, 15, 16) * E1(32) ** 2 + 100 * (E1(200) / 10) ** 200
    out = dict(R1=M.C * R1, R2=M.C * R2, R3=M.C * R3, J1=M.C * J1, J1prime=M.C * J1b, J2=M.C * J2, rho=M.C * rho / ep,
               payoff=ep * CJ + M.T * vk / (2 * ep))
    assert all(lo(x) >= 0 for x in out.values())
    out["total"] = sum(out.values(), iv.mpf(0))
    out["tau0"] = tau0
    return out


def run_slope(path, base):
    path = os.path.abspath(path)
    base = os.path.abspath(base) if base else os.path.join(os.path.dirname(path), "upstream")
    keep = sys.argv
    sys.argv = [path, "--base-dir", base]        # the program reads its arguments on import
    try:
        spec = importlib.util.spec_from_file_location("verify_slope_823", path)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod.slope()                       # raises if one of its checks fails; reads no record
    finally:
        sys.argv = keep


def main():
    pa = argparse.ArgumentParser()
    pa.add_argument("--slope-program")
    pa.add_argument("--base-dir")
    pa.add_argument("--remainder-only", action="store_true")
    pa.add_argument("--out", default="remainder_823.json")
    ar = pa.parse_args()
    if not ar.remainder_only and not ar.slope_program:
        pa.error("--slope-program is needed")
    t0 = time.time()
    s1 = sbar = None
    if not ar.remainder_only:
        s1, sbar = run_slope(ar.slope_program, ar.base_dir)[1:]
        assert lo(s1) <= hi(s1) <= hi(sbar) < 0
    t1 = time.time()
    mp.mp.dps, iv.dps = 110, 80
    M = Model()
    up = lambda x, k=8: mp.nstr(hi(x), k)
    print("u0", up(M.u0, 15), " u_c", up(M.uc, 15), " Vx,Vv,VD", up(M.Vx, 12), up(M.Vv, 12), up(M.VD, 12), " C_l", up(M.Cl), " |Phi(34)|", up(fro(M.Phi)))
    worst, wtot, cells = mp.mpf("-inf"), mp.mpf(0), []
    for j in range(CELLS):                       # cells [150+5j, 155+5j] 1e-15 with exact rational ends, rounded outward
        e0, e1 = iv.mpf(150 + 5 * j) / iv.mpf(10) ** 15, iv.mpf(155 + 5 * j) / iv.mpf(10) ** 15
        r = remainder(M, iv.mpf([e0.a, e1.b]))
        wtot = max(wtot, hi(r["total"]))
        if sbar is not None:
            b = hi(frac(7, 13) * iv.mpf(sbar.b) + iv.mpf(r["total"].b))
            cells.append(b)
            worst = max(worst, b)
    e2 = iv.mpf(2) / iv.mpf(10) ** 13
    r = remainder(M, e2)
    print("at 2e-13:", {k: up(x, 5) for k, x in r.items()})
    print("largest remainder on the band", mp.nstr(wtot, 8))
    if sbar is None:
        print("slope program not run: no result")
        return 1
    inc = hi(e2 * (frac(7, 13) * iv.mpf(sbar.b) + iv.mpf(r["total"].b)))
    ok1 = worst < lo(q(PRINTED_QUOTIENT))
    ok2 = inc < lo(q(PRINTED_INCREMENT))
    ok = bool(ok1 and ok2 and len(cells) == CELLS)
    res = dict(program="remainder_823.py", p=POW, cells=len(cells), slope_upper_end=mp.nstr(hi(s1), 21), slope_with_lag_part_upper_end=mp.nstr(hi(sbar), 21),
               largest_remainder=mp.nstr(wtot, 10), quotient_upper_bound=mp.nstr(worst, 10), increment_upper_bound_2e13=mp.nstr(inc, 10),
               below_printed_quotient=bool(ok1), below_printed_increment=bool(ok2), PASS=ok,
               seconds_slope=round(t1 - t0, 1), seconds_remainder=round(time.time() - t1, 1))
    print(json.dumps(res, indent=1))
    with open(ar.out, "w") as fh:
        json.dump(res, fh, indent=1)
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (AssertionError, RuntimeError, ArithmeticError, ValueError, OSError) as exc:
        print("FAIL", type(exc).__name__, exc)
        sys.exit(1)
