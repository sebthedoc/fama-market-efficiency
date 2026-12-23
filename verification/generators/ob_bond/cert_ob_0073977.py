#!/usr/bin/env python3
"""Interval certificate for the two-account bond bound at the benchmark.

Certifies   lim_{H->oo} inf_{v in [0.18,0.22]} D_H(v, 0.05) >= 0.0073977

from the inequality of the two-account bond theorem (label ob:thm:main):

  lim inf_{v in I} D_H(v,C) >= inf_{v in I} [ min{ E M_lam(Z_w), C - kappa0(v) }
                                              - C E psi_tau(Z_v) ].

The theorem itself is taken as given. Every input of its right-hand side is
enclosed here. Arithmetic used:

  * mpmath.iv (outward rounded intervals) for all real quantities;
  * fractions.Fraction (exact) for the gain bound (Sturm sequence) and for
    comparisons of interval endpoints;
  * Python integers (exact) for the minimisation and the quadrature, on values
    rounded outward to multiples of 1/SCALE.

erf is not provided by mpmath.iv. It is evaluated here by a series with
positive terms and an explicit geometric remainder (function erf_pos).

No binary floating point number enters any certified quantity.
Needs mpmath only. Single process.
"""
import platform
import sys
import time
from fractions import Fraction as F
from operator import add

import mpmath
from mpmath import iv
from mpmath.libmp import to_rational

iv.dps = 40
T0 = time.time()


def say(msg):
    print(msg, flush=True)


def require(cond, what):
    if not cond:
        raise SystemExit("CERTIFICATE FAILED: " + what)


# ---- interval helpers -------------------------------------------------------
def lo(x):
    """Lower endpoint as an exact rational."""
    p, q = to_rational(x._mpi_[0])
    return F(int(p), int(q))


def hi(x):
    p, q = to_rational(x._mpi_[1])
    return F(int(p), int(q))


def ivq(q):
    """Interval enclosing the exact rational q."""
    return iv.mpf(q.numerator) / q.denominator


def rat(s):
    """Interval enclosing the rational number written as s."""
    return ivq(F(s))


def hull(x, y):
    return iv.mpf([min(x.a, y.a), max(x.b, y.b)])


def dec(q, n=15, up=False):
    """Decimal string of an exact rational, rounded down (or up) at n places."""
    s = q * 10**n
    m = s.numerator // s.denominator
    if up and m != s:
        m += 1
    sign = "-" if m < 0 else ""
    m = abs(m)
    return f"{sign}{m // 10**n}.{m % 10**n:0{n}d}"


def show(name, x, n=15):
    say(f"  {name} in [{dec(lo(x), n)}, {dec(hi(x), n, True)}]")


# ---- erf, erfc --------------------------------------------------------------
TWO_OVER_SQRTPI = 2 / iv.sqrt(iv.pi)
CUT = F(13, 2)
_CUTTAIL = iv.exp(-rat("169/4"))          # exp(-6.5^2) >= erfc(x), x >= 6.5


def erf_pos(x):
    """Enclosure of erf at an exact interval point or narrow interval x >= 0.

    erf(x) = (2/sqrt pi) exp(-x^2) sum_{n>=0} 2^n x^(2n+1) / (1*3*...*(2n+1)).
    All terms are >= 0 and t_{n+1}/t_n = 2x^2/(2n+3). Once that ratio is at
    most 1/2 the tail after t_n is at most 2 t_{n+1}.
    """
    if lo(x) >= CUT:
        return iv.mpf([(1 - _CUTTAIL).a, 1])
    x2 = x * x
    two_x2 = 2 * x2
    two_x2_hi = hi(two_x2)
    term, total, n = x, x, 0
    while True:
        nxt = term * two_x2 / (2 * n + 3)
        if 2 * two_x2_hi <= 2 * n + 3 and hi(nxt) < F(1, 10**34):
            rem_hi = 2 * nxt
            total = total + iv.mpf([0, rem_hi.b])
            break
        total = total + nxt
        term, n = nxt, n + 1
    return TWO_OVER_SQRTPI * iv.exp(-x2) * total


def erf_point(x_lo_or_hi):
    """erf at the exact rational x, any sign."""
    q = x_lo_or_hi
    y = ivq(abs(q))
    v = erf_pos(y)
    return v if q >= 0 else -v


def erf_iv(x):
    """erf is increasing: enclose at the two endpoints of x."""
    a = erf_point(lo(x))
    b = erf_point(hi(x))
    return iv.mpf([a.a, b.b])


def erfc_iv(x):
    return 1 - erf_iv(x)


say("cert_ob_0073977: interval certificate for the two-account bond bound")
say(f"python {platform.python_version()}, mpmath {mpmath.__version__}, "
    f"iv precision {iv.prec} bits")

# ---- self test of erf -------------------------------------------------------
# Published digits of erf(1/2), erf(1), erf(2), erfc(5) (guard against coding
# errors only; the proof of correctness is the remainder bound above).
for arg, ref, fn in (("1/2", "0.5204998778130465376827466538919645", erf_iv),
                     ("1", "0.8427007929497148693412206350826093", erf_iv),
                     ("2", "0.9953222650189527341620692563672529", erf_iv),
                     ("5", "0.0000000000015374597944280348501883", erfc_iv)):
    val = fn(rat(arg))
    require(lo(val) - F(1, 10**30) <= F(ref) <= hi(val) + F(1, 10**30),
            "erf self test at " + arg)
    require(hi(val) - lo(val) < F(1, 10**28), "erf width at " + arg)
say("erf/erfc self test passed (width < 1e-28)")

# ---- calibration (exact rationals) ------------------------------------------
a = rat("3/10")
k = rat("1/20")
f = rat("1/5")
tau = rat("1/10")
C = rat("1/20")          # Sigma = sigma = 1 throughout
Cq = F(1, 20)
CL, CR = F("0.18"), F("0.22")          # the interval I
VLOW = F("0.10")


def l(u):
    return iv.sqrt(1 - 2 * a * u)


# ---- step 0: v0, T, w, J(w) --------------------------------------------------
say("\n[0] calibration roots")


def Fv0(u):
    """max_T J(u,T) - f = sqrt(1-2au) (1 - sqrt(2k/u)) - f."""
    return l(u) * (1 - iv.sqrt(2 * k / u)) - f


def bisect(fun, left, right, increasing, steps):
    """Shrink [left,right] around the zero of a strictly monotone function."""
    for _ in range(steps):
        mid = (left + right) / 2
        val = fun(ivq(mid))
        if hi(val) < 0:
            neg = True
        elif lo(val) > 0:
            neg = False
        else:
            break
        if neg == increasing:
            left = mid
        else:
            right = mid
    return left, right


# Fv0 < 0 on (0, 1/10] since 1 - sqrt(2k/u) <= 0 there; Fv0' > 0 on [1/10, 1/5].
N0 = 400
for j in range(N0):
    u = hull(ivq(F(1, 10) + F(j, 10 * N0)), ivq(F(1, 10) + F(j + 1, 10 * N0)))
    d = -a / l(u) * (1 - iv.sqrt(2 * k / u)) + l(u) * iv.sqrt(2 * k) / (2 * u * iv.sqrt(u))
    require(lo(d) > 0, "Fv0 not increasing")
require(hi(Fv0(rat("1/10"))) < 0 and lo(Fv0(rat("1/5"))) > 0, "v0 bracket")
v0l, v0r = bisect(Fv0, F(1, 10), F(1, 5), True, 110)
v0 = hull(ivq(v0l), ivq(v0r))
T_root = iv.sqrt((1 - 2 * a * v0) / (2 * k * v0))
T_lit = rat("7.50667866457336")
require(abs(lo(v0) - F("0.160384346142429")) < F(1, 10**14), "v0 literal")
require(abs(lo(T_root) - F("7.50667866457336")) < F(1, 10**13), "T literal")
# T covers both the exact root value and the printed 15-digit literal.
T = hull(T_root, T_lit)
show("v0", v0, 18)
show("T (root and printed literal)", T, 18)


def Jp(u):
    """J'(u) = -a/l_u + 1/(2 T u^2), strictly decreasing."""
    return -a / l(u) + 1 / (2 * T * u * u)


require(lo(Jp(rat("2/5"))) > 0 and hi(Jp(rat("1/2"))) < 0, "w bracket")
wl, wr = bisect(Jp, F(2, 5), F(1, 2), False, 110)
# Bisection stops when T's width makes the sign undecided. Widen and re-verify.
pad = F(1, 10**12)
wl, wr = wl - pad, wr + pad
require(lo(Jp(ivq(wl))) > 0, "w left sign")
require(hi(Jp(ivq(wr))) < 0, "w right sign")
w = hull(ivq(wl), ivq(wr))
lw = l(w)
# J is stationary at w, so J(w) over the box w overestimates the width only slightly.
Jw = lw - (1 - 2 * a * w) / (2 * T * w) - k * T
show("w", w, 18)
show("J(w)", Jw, 12)
require(F("0.4367262465") < lo(w) and hi(w) < F("0.4367262466"), "w value")

# ---- Assumption 5.4 on I ------------------------------------------------------
require(VLOW < lo(v0) and hi(v0) < CL and CR < lo(w), "ordering v_low < v0 < v < w")
vL = rat("0.18")
require(hi(l(vL) / vL) < lo(T), "b_v < T")          # b_v = l_v/v is decreasing
JvL = l(vL) - (1 - 2 * a * vL) / (2 * T * vL) - k * T
require(lo(JvL) > hi(f), "J(v) > f")                 # J increasing on (0,w)
say("  Assumption 5.4 holds on all of I (v_low=0.10): ordering, b_v<T, J(v)>f")

# ---- the bond -----------------------------------------------------------------
c0, c1, c2 = F("0.953"), F("2.39"), F("-1.42")
r0, r1, r2 = F("0.2993"), F("3.786"), F("2.258")
LAM = F("0.4805")
THETA = [F("0.364"), F("0.569"), F("0.773")]
WT = [F("0.272"), F("0.388"), F("0.340")]
require(sum(WT) == 1 and min(WT) > 0 and min(r0, r1, r2) > 0, "bond parameters")

# ---- step 1: H-infinity gain bound, exact ------------------------------------
say("\n[1] gain bound  sup_w |k(iw) (a+iw)/(kappa_w+iw)| <= 0.4805  (exact Sturm)")
kappa_w = 1 / w - a
show("kappa_w", kappa_w, 18)
dlo = F((lo(kappa_w) * 10**18).__floor__(), 10**18)
require(0 < dlo <= lo(kappa_w), "kappa_w lower bound")
say(f"  rational lower bound used (modulus is decreasing in kappa_w): {dec(dlo, 18)}")


def mul(u_, v_):
    out = [F(0)] * (len(u_) + len(v_) - 1)
    for i, x_ in enumerate(u_):
        for j, y_ in enumerate(v_):
            out[i + j] += x_ * y_
    return out


def padd(*ps):
    n = max(len(q) for q in ps)
    return [sum((q[i] for q in ps if i < len(q)), F(0)) for i in range(n)]


def trim(q):
    while len(q) > 1 and q[-1] == 0:
        q = q[:-1]
    return q


def rem(u_, v_):
    u_ = trim(list(u_))
    while len(u_) >= len(v_) and any(u_):
        fac, shift = u_[-1] / v_[-1], len(u_) - len(v_)
        for i, y_ in enumerate(v_):
            u_[shift + i] -= fac * y_
        u_ = trim(u_[:-1] or [F(0)])
    return u_


def positive_roots(q):
    """Number of distinct roots in (0, oo) by Sturm's theorem; needs q(0) != 0."""
    q = trim(q)
    require(q[0] != 0, "q(0)=0")
    chain = [q, trim([i * q[i] for i in range(1, len(q))])]
    while len(chain[-1]) > 1:
        nxt = [-z for z in rem(chain[-2], chain[-1])]
        if not any(nxt):
            break
        chain.append(trim(nxt))

    def changes(vals):
        vals = [z for z in vals if z != 0]
        return sum(1 for i, j in zip(vals, vals[1:]) if i * j < 0)

    return changes([c[0] for c in chain]) - changes([c[-1] for c in chain])


def gain_polynomial(lam_):
    """lam^2 |den|^2 - |num|^2 as a polynomial in x = w^2."""
    N = padd(mul([c0], mul([r1, F(-1)], [r2, F(-1)])),
             mul([c1], mul([r0, F(1)], [r2, F(-1)])),
             mul([c2], mul([r0, F(1)], [r1, F(-1)])))
    N = N + [F(0)] * (3 - len(N))
    num2 = padd(mul([N[0], -N[2]], [N[0], -N[2]]), [F(0), N[1] ** 2])
    den = [F(1)]
    for root in (r0, r1, r2, dlo):
        den = mul(den, [root**2, F(1)])
    return trim(padd(mul([lam_**2], den),
                     [-z for z in mul(num2, [F(9, 100), F(1)])]))


poly = gain_polynomial(LAM)
require(len(poly) == 5, "degree four")
nroots = positive_roots(poly)
require(poly[0] > 0 and poly[-1] > 0 and nroots == 0, "gain bound")
say(f"  degree {len(poly) - 1} in w^2, p(0)>0, leading coefficient>0, "
    f"positive roots: {nroots}")
# negative control: a smaller lambda must be rejected
bad = gain_polynomial(F("0.4804"))
require(not (bad[0] > 0 and positive_roots(bad) == 0), "negative control")
say("  negative control: lambda=0.4804 is rejected, as it must be")

# ---- step 2: variances, monotonicity in v ------------------------------------
say("\n[2] residual variances and monotonicity in v")
ic = [ivq(c) for c in (c0, c1, c2)]
ir = [ivq(r) for r in (r0, r1, r2)]
norm2 = ic[0]**2 / (2 * ir[0]) + sum(ic[i] * ic[j] / (ir[i] + ir[j])
                                     for i in (1, 2) for j in (1, 2))


def variance(u):
    """v(u) = 1/(2a) + ||k||^2 - 2 l_u b(u)."""
    kap = 1 / u - a
    b = ic[0] / (ir[0] + a) + ic[1] / (ir[1] + kap) + ic[2] / (ir[2] + kap)
    return 1 / (2 * a) + norm2 - 2 * l(u) * b


def panel(j, n):
    left = CL + (CR - CL) * F(j, n)
    right = CL + (CR - CL) * F(j + 1, n)
    return hull(ivq(left), ivq(right))


NP = 400
dmin = None
for j in range(NP):
    u = panel(j, NP)
    b = ic[0] / (ir[0] + a) + ic[1] / (ir[1] + 1 / u - a) + ic[2] / (ir[2] + 1 / u - a)
    db = ic[1] / (u * (ir[1] - a) + 1)**2 + ic[2] / (u * (ir[2] - a) + 1)**2
    deriv = 2 * (a * b / l(u) - l(u) * db)
    require(lo(deriv) > 0, "v(v) not increasing on a panel")
    dmin = lo(deriv) if dmin is None else min(dmin, lo(deriv))
say(f"  d v(v)/dv >= {dec(dmin, 6)} > 0 on {NP} panels covering I")

Vw = variance(w)
Vmax = variance(rat("0.22")) + tau**2
show("v(w)", Vw, 12)
show("v(0.22)+tau^2", Vmax, 12)
require(lo(Vw) > 0, "v(w)>0")

Ephi = sum(ivq(al) * erfc_iv(ivq(th) / iv.sqrt(2 * Vmax))
           for al, th in zip(WT, THETA))
CEphi = C * Ephi
show("max_I C E psi_tau(Z_v)", CEphi, 15)

# ---- step 3: the flow entry C - kappa0(v) ------------------------------------
say("\n[3] flow entry")


def kappa0(u):
    lv = l(u)
    r = iv.sqrt(a * a + 2 * a * T * lv)
    Pp = (a + T * lv - r) / (2 * T * lv * lv)
    return (1 + lv * lv) * Pp - k * T - Jw


kmax = max(hi(kappa0(panel(j, NP))) for j in range(NP))
show("kappa0(0.18)", kappa0(rat("0.18")), 9)
show("kappa0(0.22)", kappa0(rat("0.22")), 9)
say(f"  max_I kappa0 <= {dec(kmax, 9, True)}  ({NP} panels)")
require(kmax < F("0.0056"), "kappa0")
flow_entry = Cq - kmax
say(f"  C - kappa0 >= {dec(flow_entry, 9)}")

# ---- step 4: E M_lambda(Z_w) --------------------------------------------------
# M(z) = inf_u [ (z-u)^2/(2 T lam^2) + C psi_tau(u) ].
# (a) psi_tau is even and nondecreasing in |u|. Hence for z >= 0 the infimum
#     may be taken over 0 <= u <= z (replace u<0 by -u, then u>z by z), and M
#     is even and nondecreasing in |z|.
# (b) For z-u > lam sqrt(2TC) the penalty exceeds C >= M(z).
# (c) The bracket g(u) has g'' <= K := 1/(T lam^2) + 2 C exp(-1/2)/(sqrt(2 pi)
#     tau^2), so on a cell of length h:  g >= min(endpoint values) - K h^2/8.
say("\n[4] infimal convolution and outer integral")
INV = 10000                      # grid step h = 1/INV
h = F(1, INV)
ZMAX = 3
N = ZMAX * INV
SCALE = 10**30
lam = rat("0.4805")


def floor_s(q):
    return (q * SCALE).__floor__()


def ceil_s(q):
    return (q * SCALE).__ceil__()


# reach: smallest K with (K h)^2 >= 2 T C lam^2, plus two cells
need = hi(2 * T * C * lam**2)
K = 0
while (K * h)**2 < need:
    K += 1
K += 2
require(lo((iv.mpf(K - 1) / INV)**2 / (2 * T * lam**2)) > Cq, "reach")

pen_lo, pen_hi = [], []
unit = 1 / (2 * T * lam**2)
for m in range(K + 1):
    p = iv.mpf(m * m) / (INV * INV) * unit
    pen_lo.append(floor_s(lo(p)))
    pen_hi.append(ceil_s(hi(p)))

inv_tau_rt2 = 1 / (tau * iv.sqrt(2))
ith = [ivq(th) for th in THETA]
iwt = [ivq(al) for al in WT]
thr = CUT * F(1415, 10**4)          # |u -+ theta| >= thr => |argument| >= 6.5
require(lo(ivq(thr) * inv_tau_rt2) >= CUT, "erf cut")
FULL = erf_pos(iv.mpf(7))           # enclosure of erf(x) for x >= 6.5


def psi_tau(j):
    """psi_tau(j h) = sum_i w_i [ 1 + (erf((u-th)/(tau rt2)) - erf((u+th)/(tau rt2)))/2 ]."""
    uq = F(j, INV)
    total = 0
    for al, th, ithv in zip(iwt, THETA, ith):
        vals = []
        for q, sgn_th in ((uq - th, -1), (uq + th, 1)):
            if abs(q) >= thr:
                vals.append(FULL if q > 0 else -FULL)
            else:
                x = (iv.mpf(j) / INV + sgn_th * ithv) * inv_tau_rt2
                vals.append(erf_iv(x))
        total += al * (1 + (vals[0] - vals[1]) / 2)
    return total


g_lo, g_hi = [], []
for j in range(N + 1):
    g = C * psi_tau(j)
    g_lo.append(max(0, floor_s(lo(g))))
    g_hi.append(ceil_s(hi(g)))
    if j and j % 5000 == 0:
        say(f"  C psi_tau tabulated at {j}/{N} nodes ({time.time() - T0:.0f} s)")

Kcurv = 1 / (T * lam**2) + 2 * C * iv.exp(-iv.mpf(1) / 2) / (iv.sqrt(2 * iv.pi) * tau**2)
corr = ceil_s(hi(Kcurv / (8 * INV * INV)))
show("curvature bound K", Kcurv, 9)
say(f"  cell correction K h^2/8 <= {dec(F(corr, SCALE), 12, True)}")

M_lo, M_hi = [], []
rev_lo, rev_hi = pen_lo[::-1], pen_hi[::-1]       # index t <-> penalty K-t cells
running = 0
for i in range(N + 1):
    s = max(0, i - K)
    off = K - (i - s)
    low = min(map(add, rev_lo[off:], g_lo[s:i + 1])) - corr
    running = max(running, low, 0)                # M is nondecreasing
    M_lo.append(running)
    M_hi.append(min(map(add, rev_hi[off:], g_hi[s:i + 1])))
say(f"  M enclosed at {N + 1} nodes, window {K} cells ({time.time() - T0:.0f} s)")

# outer integral: |Z| with Z ~ N(0, v(w)); M nondecreasing, so
#   E M >= M(0) + sum_{i>=1} (M_lo_i - M_lo_{i-1}) P(|Z| >= z_i)   (Abel sum)
# with P(|Z| >= z) = erfc(z / sqrt(2 v)) taken at the lower endpoint of v.
v_lo_q, v_hi_q = lo(Vw), hi(Vw)
sc_lo = 1 / iv.sqrt(2 * ivq(v_lo_q))
sc_hi = 1 / iv.sqrt(2 * ivq(v_hi_q))
tail_lo, tail_hi = [SCALE], [SCALE]
for i in range(1, N + 1):
    z = iv.mpf(i) / INV
    # erfc is decreasing: lower bound at the largest argument, upper at the smallest.
    arg_l, arg_h = z * sc_lo, z * sc_hi
    tl = 1 - erf_point(hi(arg_l))
    th_ = 1 - erf_point(lo(arg_h))
    tail_lo.append(max(0, floor_s(lo(tl))))
    tail_hi.append(min(SCALE, ceil_s(hi(th_))))
    if i % 5000 == 0:
        say(f"  Gaussian tails at {i}/{N} nodes ({time.time() - T0:.0f} s)")

acc = M_lo[0] * SCALE
for i in range(1, N + 1):
    require(M_lo[i] >= M_lo[i - 1], "monotone")
    acc += (M_lo[i] - M_lo[i - 1]) * tail_lo[i]
EM_lo = F(acc, SCALE * SCALE)

# upper sum: M <= M_hi_i on [z_{i-1}, z_i], M <= C beyond ZMAX
acc = 0
for i in range(1, N + 1):
    acc += M_hi[i] * (tail_hi[i - 1] - tail_lo[i])
acc += ceil_s(Cq) * tail_hi[N]
EM_hi = F(acc, SCALE * SCALE)
say(f"  E M_lambda(Z_w) in [{dec(EM_lo, 12)}, {dec(EM_hi, 12, True)}]")
require(EM_lo < EM_hi, "enclosure order")

# ---- conclusion ----------------------------------------------------------------
say("\n[5] conclusion")
first = min(EM_lo, flow_entry)
LB = first - hi(CEphi)
say(f"  min(E M, C - kappa0) >= {dec(first, 12)}")
say(f"  C E psi_tau(Z_v)     <= {dec(hi(CEphi), 12, True)}")
say(f"  LB                   >= {dec(LB, 12)}")
require(LB >= F("0.0073977"), "LB >= 0.0073977")
say(f"  margin LB - 0.0073977 >= {dec(LB - F('0.0073977'), 12)}")

UB = F("0.0109828038513763")          # Certificate 5.22, imported, not rechecked
say(f"  ratio to the imported upper endpoint 0.0109828038513763: "
    f"{dec(UB / F('0.0073977'), 6, True)} (with 0.0073977)")
say("\nCERTIFIED: lim_H inf_[0.18,0.22] D_H(v,0.05) >= 0.0073977")
say(f"total time {time.time() - T0:.0f} s")
sys.exit(0)
