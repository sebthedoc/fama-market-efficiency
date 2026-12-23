#!/usr/bin/env python3
"""Interval-arithmetic verification of Theorem DR6 (unrestricted supremum 2/3).

Independent of the proof's Case 2/Case 3 shortcuts: the step values
    R_{i,j}(q) = (b_i/b_{j+1})^2 f_j - f_i ,  0 <= j < i <= NMAX,
are enclosed directly from the root equation with mpmath.iv (outward rounding)
on a cover of the whole closed range q in [0,1].

Model (chapter 4): t = sqrt(r);  F_n(t,q) = (n+1)t^2 - 1 - q t^3 (1+(n-1)t^2);
r_n(q) = t_n^2 is the unique root in (1/(n+1),1) (Theorem U, taken as given);
f_n = (1-q)/(1-q r_n), f_0 = 1;  b_n^2 = sigma^2 Delta q^2 B_n with
B_n = r_n(1-r_n) / ((1-q t_n)^2 n^2).  For n = 1 the identity 1-q t = (1-t^2)/t^2
gives 1/B_1 = (1-t^2)/t^6 and f_1 = (1+t-t^2)/(t^2(1+2t)), both regular at q = 1.

Sections
  A  exact rational cutoffs and polynomial identities (fractions.Fraction)
  B  exit step (1,0): 2/3 - R_{1,0} = (1-t) c(t), c > 0 enclosed on the whole range
  C  all other steps i <= NMAX on q in [0,1]: R < 2/3, plus sharper bounds
  D  Case-3 surrogate f_1 - (1-q) on the whole monopoly range
  E  sharpness: the approaching family is realized, three parameter sets
  F  the two first-order constants quoted in the remark
Exit code 0 iff every check passes.
"""
import sys, time
from fractions import Fraction as Fr
from mpmath import iv, mp, mpf

NMAX = 40          # steps with i <= NMAX are enclosed directly
QCUT = Fr(999, 1000)   # sharper sign/one-third bounds are claimed for q <= QCUT
MINW = 1e-9
FAILS = []

def LO(x):
    """Lower endpoint of an interval as a plain mpf (exact)."""
    return mp.make_mpf(iv.convert(x)._mpi_[0])

def HI(x):
    """Upper endpoint of an interval as a plain mpf (exact)."""
    return mp.make_mpf(iv.convert(x)._mpi_[1])

def check(name, ok, info=""):
    print(f"  [{'PASS' if ok else 'FAIL'}] {name} {info}")
    if not ok:
        FAILS.append(name)

def ivq(x):  # exact rational -> enclosing interval
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)

# ---------------------------------------------------------------- A
def section_A():
    print("A. exact rational arithmetic")
    qT = lambda t: (2*t*t - 1) / t**3
    f1 = lambda t: (1 + t - t*t) / (t*t*(1 + 2*t))
    t0 = Fr(13, 16)
    check("q(13/16) = 1312/2197", qT(t0) == Fr(1312, 2197))
    check("f1(13/16) = 2360/3549", f1(t0) == Fr(2360, 3549))
    check("1312/2197 < 2/3 (3936 < 4394)", 3*1312 == 3936 and 3936 < 2*2197)
    check("2360/3549 < 2/3 (7080 < 7098)", 3*2360 == 7080 and 7080 < 2*3549)
    check("1/2 < t0^2 < 1", Fr(1, 2) < t0*t0 < 1)
    # polynomial identities: degree <= 5, checked exactly at 12 rational points
    pts = [Fr(k, 17) for k in range(3, 15)]
    ids = {
      "(1-t)(1+t-t^2) = 1-2t^2+t^3": lambda t: (1-t)*(1+t-t*t) - (1-2*t*t+t**3),
      "(1-t)(1+2t) = 1+t-2t^2": lambda t: (1-t)*(1+2*t) - (1+t-2*t*t),
      "1-q = (1-t)(1+t-t^2)/t^3": lambda t: (1-qT(t)) - (1-t)*(1+t-t*t)/t**3,
      "1-q t^2 = (1-t)(1+2t)/t": lambda t: (1-qT(t)*t*t) - (1-t)*(1+2*t)/t,
      "1-q t = (1-t^2)/t^2": lambda t: (1-qT(t)*t) - (1-t*t)/(t*t),
      "(1-q)/(1-q t^2) = f1(t)": lambda t: (1-qT(t))/(1-qT(t)*t*t) - f1(t),
      "f1 - 1/3 = (1-t)(2t^2+6t+3)/(3t^2(1+2t))":
          lambda t: f1(t) - Fr(1, 3) - (1-t)*(2*t*t+6*t+3)/(3*t*t*(1+2*t)),
      "f1-(1-q) = (1+t-t^2)(2t^2-1)/(t^3(1+2t))":
          lambda t: f1(t) - (1-qT(t)) - (1+t-t*t)*(2*t*t-1)/(t**3*(1+2*t)),
      "q t^3 = 2t^2-1 (root equation, n = 1)":
          lambda t: (qT(t) * t**3) - (2*t*t - 1),
    }
    for name, g in ids.items():
        check("identity " + name, all(g(t) == 0 for t in pts))

# ---------------------------------------------------------------- B
def section_B():
    print("B. exit step (i,j)=(1,0): 2/3 - R_{1,0} = (1-t) c(t)")
    lo = LO(iv.sqrt(iv.mpf(1)/2))            # lower end <= 1/sqrt 2
    edges = [lo + (mpf(1) - lo) * k / 400 for k in range(401)]
    cmin, cmax = None, None
    for a, b in zip(edges[:-1], edges[1:]):
        T = iv.mpf([a, b])
        c = (2*T*T + 6*T + 3) / (3*T*T*(1 + 2*T))
        cmin = LO(c) if cmin is None else min(cmin, LO(c))
        cmax = HI(c) if cmax is None else max(cmax, HI(c))
    check("c(t) > 0 on [1/sqrt2,1]  =>  R_{1,0} < 2/3 for every t < 1 (non-attainment)",
          cmin > 0, f"c in [{float(cmin):.6f}, {float(cmax):.6f}]")
    T = iv.mpf([mpf(1) - mpf(10)**-6, 1])
    c = (2*T*T + 6*T + 3) / (3*T*T*(1 + 2*T))
    check("c(t) -> 11/9 at t = 1 (rate 2/3 - R_{1,0} ~ (11/9)(1-t))",
          abs(LO(c) - mpf(11)/9) < 1e-5 and abs(HI(c) - mpf(11)/9) < 1e-5,
          f"c([1-1e-6,1]) in [{float(LO(c)):.8f}, {float(HI(c)):.8f}]")
    T = iv.mpf([mpf(3)/4, 1])
    c = (2*T*T + 6*T + 3) / (3*T*T*(1 + 2*T))
    check("c(t) < 3 on [3/4,1] (Lean lemma phi1_sub_third_lt)", HI(c) < 3, f"c <= {float(HI(c)):.4f}")

# ---------------------------------------------------------------- C
def Ffloat(n, t, q):
    return (n + 1)*t*t - 1 - q*t**3*(1 + (n - 1)*t*t)

_root_cache = {}
def root_float(n, q):
    key = (n, q)
    if key not in _root_cache:
        a, b = (1.0/(n + 1))**0.5, 1.0
        for _ in range(70):
            m = 0.5*(a + b)
            if Ffloat(n, m, q) < 0: a = m
            else: b = m
        _root_cache[key] = 0.5*(a + b)
    return _root_cache[key]

def Fiv(n, t, Q):
    t = iv.mpf(t)
    return (n + 1)*t*t - 1 - Q*t**3*(1 + (n - 1)*t*t)

def enclose_t(n, ql, qh, Q):
    """Verified enclosure of t_n(q) for all q in Q=[ql,qh].
    F_n(.,q) < 0 left of the unique root and > 0 right of it, so a point with
    F_n(t,Q) < 0 (resp. > 0) for the whole interval Q is a lower (upper) bound."""
    pad = 1e-12
    tl = root_float(n, ql) - pad
    floor = LO(iv.sqrt(iv.mpf(1)/(n + 1)))
    if tl <= floor:
        tl = floor                      # root > 1/sqrt(n+1) for q > 0, = at q = 0
    elif not HI(Fiv(n, tl, Q)) < 0:
        return None
    th = root_float(n, qh) + pad
    if th >= 1:
        th = mpf(1)                     # root < 1 always (= 1 only for n=1, q=1)
    elif not LO(Fiv(n, th, Q)) > 0:
        return None
    return iv.mpf([tl, th])

def box_quantities(ql, qh):
    Q = iv.mpf([ql, qh])
    f = {0: iv.mpf(1)}
    B = {}
    for n in range(1, NMAX + 1):
        T = enclose_t(n, ql, qh, Q)
        if T is None:
            return None
        r = T*T
        if n == 1:
            f[1] = (1 + T - r) / (r*(1 + 2*T))
            invB1 = (1 - r) / r**3
            # clip: 1-r >= 0 exactly
            invB1 = iv.mpf([max(LO(invB1), 0), HI(invB1)])
        else:
            den = 1 - Q*r
            if not LO(den) > 0:
                return None
            f[n] = (1 - Q) / den
            d2 = 1 - Q*T
            if not LO(d2) > 0:
                return None
            B[n] = r*(1 - r) / (d2*d2*n*n)
    return f, B, invB1

def section_C():
    print(f"C. all steps 0 <= j < i <= {NMAX}, (i,j) != (1,0), on q in [0,1]")
    qcut = float(QCUT)
    stack = [(k/64, (k + 1)/64) for k in range(64)]
    # make QCUT a box edge
    stack = [(a, b) for (a, b) in stack if b <= qcut or a >= qcut] + \
            [(a, qcut) for (a, b) in stack if a < qcut < b] + \
            [(qcut, b) for (a, b) in stack if a < qcut < b]
    stats = dict(boxes=0, max_j0=-9, max_j0_arg=None, max_j1=-9, max_j1_arg=None,
                 max_j0_low=-9, max_j1_low=-9, max_rent=-9, max_rent_arg=None)
    two3 = iv.mpf(2)/3; third = (iv.mpf(1)/3)
    bad = []
    while stack:
        ql, qh = stack.pop()
        ok = True
        res = box_quantities(ql, qh)
        loc = {}
        if res is None:
            ok = False
        else:
            f, B, invB1 = res
            low = qh <= qcut
            mj0 = mj1 = mr = -9; aj0 = aj1 = ar = None
            # rent descent b_{n+1} < b_n on the finite range
            for n in range(1, NMAX):
                ratio = B[2]*invB1 if n == 1 else B[n + 1]/B[n]
                if HI(ratio) > mr: mr, ar = HI(ratio), (n, ql, qh)
                if not HI(ratio) < 1: ok = False
            for i in range(2, NMAX + 1):
                R = B[i]*invB1 - f[i]                     # j = 0, f_0 = 1
                if HI(R) > mj0: mj0, aj0 = HI(R), (i, 0, ql, qh)
                if not (HI(R) < 0 if low else HI(R) < 0.25): ok = False
                for j in range(1, i):
                    rho2 = iv.mpf(1) if j + 1 == i else B[i]/B[j + 1]
                    R = rho2*f[j] - f[i]
                    if HI(R) > mj1: mj1, aj1 = HI(R), (i, j, ql, qh)
                    if not (HI(R) < LO(third) if low else HI(R) < 0.334): ok = False
            loc = (low, mj0, aj0, mj1, aj1, mr, ar)
        if not ok:
            if qh - ql > MINW:
                m = 0.5*(ql + qh)
                stack += [(ql, m), (m, qh)]
            else:
                bad.append((ql, qh))
            continue
        low, mj0, aj0, mj1, aj1, mr, ar = loc
        stats["boxes"] += 1
        if mj0 > stats["max_j0"]: stats["max_j0"], stats["max_j0_arg"] = mj0, aj0
        if mj1 > stats["max_j1"]: stats["max_j1"], stats["max_j1_arg"] = mj1, aj1
        if mr > stats["max_rent"]: stats["max_rent"], stats["max_rent_arg"] = mr, ar
        if low:
            stats["max_j0_low"] = max(stats["max_j0_low"], mj0)
            stats["max_j1_low"] = max(stats["max_j1_low"], mj1)
    print(f"  accepted boxes: {stats['boxes']}, unresolved: {len(bad)} {bad[:3]}")
    full = not bad
    check("cover of q in [0,1] complete", full)
    check("R_{i,j} < 2/3 for all steps other than (1,0), all q in [0,1]",
          full and max(stats["max_j0"], stats["max_j1"]) < LO(two3),
          f"max upper bound {float(max(stats['max_j0'], stats['max_j1'])):.6f}")
    check("j = 0, i >= 2: R_{i,0} < 1/4 on [0,1] (Case 2)", full and stats["max_j0"] < 0.25,
          f"max upper bound {float(stats['max_j0']):.3e} at (i,j,box)={stats['max_j0_arg']}")
    check(f"j = 0, i >= 2: R_{{i,0}} < 0 on [0,{QCUT}] (sharper, remark)",
          full and stats["max_j0_low"] < 0, f"max upper bound {float(stats['max_j0_low']):.3e}")
    check("j >= 1: R_{i,j} < 0.334 on [0,1] (sharper than Case 3)", full and stats["max_j1"] < 0.334,
          f"max upper bound {float(stats['max_j1']):.6f} at (i,j,box)={stats['max_j1_arg']}")
    check(f"j >= 1: R_{{i,j}} < 1/3 on [0,{QCUT}] (sharper, remark)",
          full and stats["max_j1_low"] < LO(third),
          f"max upper bound {float(stats['max_j1_low']):.6f}")
    check(f"rent descent (b_(n+1)/b_n)^2 < 1 for n < {NMAX}, q in [0,1]",
          full and stats["max_rent"] < 1,
          f"max upper bound {float(stats['max_rent']):.6f} at (n,box)={stats['max_rent_arg']}")

# ---------------------------------------------------------------- D
def section_D():
    print("D. Case-3 surrogate g(t) = f_1 - (1-q) = (1+t-t^2)(2t^2-1)/(t^3(1+2t))")
    lo = LO(iv.sqrt(iv.mpf(1)/2))
    n = 4000
    edges = [lo + (mpf(1) - lo) * k / n for k in range(n + 1)]
    gmax, arg = -9, None
    for a, b in zip(edges[:-1], edges[1:]):
        T = iv.mpf([a, b])
        g = (1 + T - T*T)*(2*T*T - 1) / (T**3*(1 + 2*T))
        if HI(g) > gmax: gmax, arg = HI(g), (float(a), float(b))
    check("g < 2/3 on [1/sqrt2,1]", gmax < LO(iv.mpf(2)/3), f"max upper bound {float(gmax):.6f} at t in {arg}")
    check("g < 0.34 on [1/sqrt2,1] (peak 0.3391; g exceeds 1/3, as the remark says)", gmax < 0.34)
    T = iv.mpf('0.9825')
    g = (1 + T - T*T)*(2*T*T - 1) / (T**3*(1 + 2*T))
    check("g(0.9825) > 1/3 (surrogate cannot give 1/3)", LO(g) > HI(iv.mpf(1)/3), f"g = {float(LO(g)):.6f}")

# ---------------------------------------------------------------- E
def section_E():
    print("E. sharpness: equilibria of the entry game approaching 2/3")
    iv.dps = 50; mp.dps = 50
    one = iv.mpf(1)
    nuDelta = Fr(1, 10**10); dl = Fr(1, 10**11); ep = Fr(1, 10**11)
    for (sg, nu, S, N) in [(Fr(21, 10), Fr(2, 5), Fr(37, 10), 1),
                           (Fr(3, 5), Fr(16, 5), Fr(11, 10), 2),
                           (Fr(17, 10), Fr(13, 10), Fr(17, 20), 10)]:
        tag = f"(sigma,nu,S,N)=({float(sg)},{float(nu)},{float(S)},{N})"
        Delta = ivq(nuDelta) / ivq(nu)
        q = iv.exp(-ivq(nuDelta))
        qT = lambda t: (2*t*t - 1) / t**3
        # t_1: q(t) strictly increasing (Lean: qT_strictMono) -> bracket by sign
        qm = mp.exp(-mpf(nuDelta.numerator)/nuDelta.denominator)
        t_mid = mp.findroot(lambda t: (2*t*t - 1)/t**3 - qm, mpf(1) - mpf(nuDelta.numerator)/nuDelta.denominator)
        tl, th = t_mid - mpf(10)**-40, t_mid + mpf(10)**-40
        ok_br = HI(qT(iv.mpf(tl))) < LO(q) and LO(qT(iv.mpf(th))) > HI(q) and th < 1
        T = iv.mpf([tl, th])
        f1 = (1 + T - T*T) / (T*T*(1 + 2*T))
        theta1 = q * T**3 / iv.sqrt(1 - T*T)          # Theta(r_1,q), via 1-q t = (1-t^2)/t^2
        b1 = ivq(sg) * iv.sqrt(Delta) * theta1
        k = b1 * iv.sqrt(ivq(S) * (1 - ivq(dl)))
        klim = ivq(sg) * iv.sqrt(ivq(S) / (2*ivq(nu)))
        # s_1 = S(1-delta) < S by construction; s' = s_1(1-eps) < s_1 => n(s') = 0
        ok_n = ok_br
        if N >= 2:
            # n(S) = 1 needs s_i > S for 2 <= i <= N, i.e. (b_1/b_i)^2 (1-delta) > 1
            for i in range(2, N + 1):
                a_, b_ = mp.sqrt(mpf(1)/(i + 1)), mpf(1)
                for _ in range(200):
                    m = (a_ + b_)/2
                    if (i + 1)*m*m - 1 - qm*m**3*(1 + (i - 1)*m*m) < 0: a_ = m
                    else: b_ = m
                tli, thi = a_ - mpf(10)**-40, b_ + mpf(10)**-40
                Fi = lambda t: (i + 1)*t*t - 1 - q*t**3*(1 + (i - 1)*t*t)
                ok_n = ok_n and HI(Fi(iv.mpf(tli))) < 0 and LO(Fi(iv.mpf(thi))) > 0
                Ti = iv.mpf([tli, thi]); ri = Ti*Ti
                thetai = q * iv.sqrt(ri*(1 - ri)) / (1 - q*Ti)
                bi = ivq(sg) * iv.sqrt(Delta) * thetai / i
                s_i_over_S = (b1/bi)**2 * (1 - ivq(dl))
                ok_n = ok_n and LO(s_i_over_S) > 1
        val = (1 - ivq(dl)) * (1 - ivq(ep)) - f1
        two3 = iv.mpf(2)/3
        check(f"{tag}: n(S)=1, n(s')=0 verified", bool(ok_n))
        check(f"{tag}: 2/3 - 2e-10 < R(S)/S lower bound < 2/3",
              LO(val) > HI(two3) - mpf(2)/10**10 and HI(val) < LO(two3),
              f"(1-d)(1-e)-f1 in [{mp.nstr(LO(val), 18)}, {mp.nstr(HI(val), 18)}]")
        check(f"{tag}: k within 1e-9 (relative) of sigma sqrt(S/(2 nu))",
              abs(LO(k)/HI(klim) - 1) < 1e-9 and abs(HI(k)/LO(klim) - 1) < 1e-9,
              f"k/k_lim in [{mp.nstr(LO(k)/HI(klim), 14)}, {mp.nstr(HI(k)/LO(klim), 14)}]")
    iv.dps = 15; mp.dps = 15

# ---------------------------------------------------------------- F
def section_F():
    print("F. constants of the DR6 remark near q = 1 (numerical-only claims there)")
    ql = 1 - 2.0**-20; qh = ql + 2.0**-44
    f, B, invB1 = box_quantities(ql, qh)
    e = 1 - iv.mpf([ql, qh])
    a = (B[2]*invB1 - f[2]) / e
    b = (iv.mpf(1)/3 - (f[1] - f[2])) / e
    check("R_{2,0}/(1-q) near -0.44275 at 1-q = 2^-20", abs(LO(a) + 0.44275) < 1e-3 and abs(HI(a) + 0.44275) < 1e-3,
          f"in [{float(LO(a)):.6f}, {float(HI(a)):.6f}]")
    check("(1/3 - R_{2,1})/(1-q) near 0.907091 at 1-q = 2^-20", abs(LO(b) - 0.907091) < 1e-3 and abs(HI(b) - 0.907091) < 1e-3,
          f"in [{float(LO(b)):.6f}, {float(HI(b)):.6f}]")

if __name__ == "__main__":
    t0 = time.time()
    iv.dps = 15
    section_A(); section_B(); section_D(); section_E(); section_C(); section_F()
    print(f"elapsed {time.time() - t0:.1f}s")
    print("RESULT:", "ALL PASS" if not FAILS else f"{len(FAILS)} FAILED: {FAILS}")
    sys.exit(0 if not FAILS else 1)
