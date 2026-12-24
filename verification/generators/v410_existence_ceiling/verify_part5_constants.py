"""Independent interval recomputation of the printed constants of Part 5 (audit, reader B4).
Formulas are typed from the printed text, not from the project's programs. Exits 1 on any failed comparison."""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys
from mpmath import iv, mpf, nstr
iv.dps = 40
I = iv.mpf
E, Lg, Sq = iv.exp, iv.log, iv.sqrt
pi = iv.pi
bad = []
lo = lambda v: mpf(v._mpi_[0])
hi = lambda v: mpf(v._mpi_[1])


def chk(name, ok, val=""):
    print(("ok   " if ok else "FAIL ") + name + (("   " + val) if val else ""))
    if not ok:
        bad.append(name)


def show(v):
    return "[%s, %s]" % (nstr(lo(v), 10), nstr(hi(v), 10))


def beta(th):
    return Lg(1 + Sq(pi / th))


# ---- ve:thm:sub, C(L) as printed
def CL(L, g):
    L = I(L)
    s2 = 1 / (32 * L)
    s = Sq(s2)
    p = 2 / I("0.235") ** 2 + 4 / g
    d = E(-(I("1.94") ** 2 - 1) * L)
    br = p * (L + beta(I("0.0006"))) + 1 / (g * E(I(1))) + 4 * I("0.0006") / I("0.03") ** 2 * (
        1 + Sq(p / 16 + (I(1) / 8 + 4 * s2) / g)) ** 2
    return g * E(s2 / (4 * g)) / (s * L) * (1 + 4 * s * Sq(d / g)) * Sq(2 * br)


for name, g, L, C in (("general", I(2), "6.5", 131), ("centred", I("0.5"), "5", 38)):
    v = CL(L, g)
    chk(f"ve:thm:sub C({L}) <= {C} {name}", hi(v) < C, show(v))
    u = 1 / (E(I(L)) - E(I(1)))
    chk(f"  uL > 1/{C}", lo(u * I(L)) > mpf(1) / C, show(u * I(L)))
    vals = [hi(CL(str(mpf(L) + 0.25 * i), g)) for i in range(400)]
    chk(f"  C(L) decreasing on a grid up to L={float(mpf(L)) + 100}", all(a > b for a, b in zip(vals, vals[1:])),
        "last " + nstr(vals[-1], 6))

# ---- ve:thm:var
for name, g, L, C in (("general", I(2), "6", 16), ("centred", I("0.5"), "5", 9)):
    L_ = I(L)
    br = 8 / I("0.92") ** 2 * (L_ + beta(I("0.004"))) + 1 / (2 * g * E(I(1))) + 4 * I("0.004") / I("0.08") ** 2
    v = 2 * Sq(g) * E(1 / (4 * I(C) ** 2)) * Sq(2 / L_ * br)
    chk(f"ve:thm:var factor at L={L} <= {C} {name}", hi(v) < C, show(v))
    u = 1 / (E(L_) - E(I(1)))
    chk(f"  uL > 1/{C}^2", lo(u * L_) > mpf(1) / C ** 2, show(u * L_))


# ---- cr:eq:R and cr:prop:C
def R(Vh, c, w, s, th, l, variance=False):
    Vh, c, w, s, th, l = [I(x) for x in (Vh, c, w, s, th, l)]
    z = (1 - w) / 2 - c
    b = l + beta(th)
    W = Vh + s * s if variance else (Sq(Vh) + 2 * s * E(-c * c / (4 * s * s))) ** 2
    assert lo(z) > 0
    return E(s * s / 2) / s * (W * (Sq(b / 2) / z + 4 * th * z * (1 + c / z) ** 2 / (w * w * Sq(2 * b)))
                               + z * E(-l - 1) / Sq(2 * b))


v1 = R("0.00253", "0.24016", "0.03094", "0.063277", "0.00023001", "2.8157")
chk("cr:prop:C(ii) R(2.53e-3) < 0.399", hi(v1) < mpf("0.399"), show(v1))
v2 = R("0.0015", "0", "0.05677", "0.040831", "0.00081671", "4.0322", True)
chk("cr:prop:jump(i) R(1.5e-3) < 0.361", hi(v2) < mpf("0.361"), show(v2))


def C_sharp(L, g, a0):
    L = I(L)
    c, w, th = I("0.24"), I("0.03"), I("0.0002")
    l = L - 1
    s2 = c * c / (2 * (L + a0))
    s = Sq(s2)
    z = (1 - w) / 2 - c
    b = l + beta(th)
    # (Pi/c0) <= C * (V/k) * L ; Vhat = g V/k ; W <= Vhat (1+2 s e^{-a0/2}/sqrt g)^2 ; e^{-l-1} <= (V/k) ; e^{s^2/(4g)}
    W = g * (1 + 2 * s * E(-I(a0) / 2) / Sq(g)) ** 2
    return E(s2 / (4 * g)) / (s * L) * (W * (Sq(b / 2) / z + 4 * th * z * (1 + c / z) ** 2 / (w * w * Sq(2 * b)))
                                         + z / Sq(2 * b))


def C_sharp_printed(L, g, a0):
    """the version the printed proof states: factor e^{s^2/2}"""
    s2 = I("0.24") ** 2 / (2 * (I(L) + a0))
    return C_sharp(L, g, a0) * E(s2 / 2 - s2 / (4 * g))


for name, g, a0, L, C in (("general", I(2), 1, "5.5", 56), ("centred", I("0.5"), 2, "4.2", 18)):
    v = C_sharp(L, g, a0)
    chk(f"cr:prop:C(i) C({L}) <= {C} {name}, with e^(s^2/(4g))", hi(v) < C, show(v))
    v = C_sharp_printed(L, g, a0)
    chk(f"  the same with e^(s^2/2) as in cr:eq:R", hi(v) < C, show(v))
    u = 1 / (E(I(L)) - E(I(1)))
    chk(f"  uL > 1/{C}", lo(u * I(L)) > mpf(1) / C, show(u * I(L)))
    vals = [hi(C_sharp(str(mpf(L) + 0.25 * i), g, a0)) for i in range(400)]
    chk("  decreasing on a grid", all(a > b for a, b in zip(vals, vals[1:])), "last " + nstr(vals[-1], 6))

# ---- cr frontier and cube root
v, vj = I("0.00253"), I("0.0015")
chk("cr:thm:front kappa 4.55e-4, 1.82e-3", lo(v * I("0.18")) >= mpf("4.55e-4") and lo(v * I("0.72")) >= mpf("1.82e-3"))
chk("cr:prop:jump kappa 2.7e-4, 1.08e-3", lo(vj * I("0.18") + I("1e-30")) >= mpf("2.7e-4") and lo(vj * I("0.72") + I("1e-30")) >= mpf("1.08e-3"))
q = E(2 * Lg(pi / 4) / 3)
low, lowc = I(4) / 9 * q * I("4.55e-4"), I(4) / 9 * q * I("1.82e-3")
chk("cr:thm:cube lower 1.7e-4, 6.8e-4", lo(low) >= mpf("1.7e-4") and lo(lowc) >= mpf("6.8e-4"), show(low) + " " + show(lowc))
up = 3 * E(Lg(4 / pi) / 3)
chk("cr:thm:cube upper 3.26", hi(up) < mpf("3.26"), show(up))
um = E(Lg(4 / (15 * pi)) / 3)
chk("  u<0.44, (1-u)^{3/2}>0.41 at k=V0/15", hi(um) < mpf("0.44") and lo((1 - um) ** I("1.5")) > mpf("0.41"),
    show(um) + " " + show((1 - um) ** I("1.5")))
# 3.6e-5 remark: ve:thm:sub only, charge raised by 0.63/(1-(1-u)^{3/2}); floor at surplus 0.37
u_ = I("0.3")
ustar = E(Lg(4 / (15 * pi)) / 3)
A = 1 - (1 - ustar) ** I("1.5")
s_ = I("0.63") / A
pib = 1 - s_ * A
ell = Lg(E(I(1)) + 131 / pib)
floor_k = pib / (2 * 131 * ell) * s_ ** 2  # V/k at the original charge
rows = []
for uu in ("0.001", "0.05", "0.2", "0.4395"):
    uu = I(uu)
    ss = I("0.63") / (1 - (1 - uu) ** I("1.5"))
    k_over = pi * uu ** 3 / 4  # k/V0
    V = pib / (2 * 131 * ell) * ss ** 2 * k_over  # V/V0
    rows.append(lo(V / E(Lg(k_over) / 3)))
chk("cr remark: ve:thm:sub alone gives >= 3.6e-5 (k V0^2)^{1/3}", min(rows) >= mpf("3.6e-5"),
    " ".join(nstr(r, 5) for r in rows))


# ---- ve:tab and ve:cor:ceiling: master inequality from the printed block bound and news lemma
def master(V, c, w, s, th, l, cent, jumps=False, H=None, v0=None):
    a, Sig, k = I("0.25"), I(1), I("0.1")
    V = I(V)
    h = Sq(2 * k) * (1 if cent else I("0.5"))
    c, w, s, th, l = I(c) * h, I(w) * h, I(s) * h, I(th), I(l)
    s2 = s * s
    tau = Lg(1 + 2 * a * s2 / Sig) / (2 * a)
    if jumps:
        q = V + s2
        m2 = V + s2
        P = 8 * (V + s2) / (h - w) ** 2
    else:
        z = (h - w) / 2 - c
        assert lo(z) > 0 and lo(h - w) > 0
        eps, epsp = E(-c * c / (2 * s2)), E(-(h - w) ** 2 / (8 * s2))
        P = 2 * V / z ** 2 + 4 * eps
        q = (Sq(V) + 4 * s * Sq(epsp)) ** 2
        m2 = (Sq(V) + Sq(c * c * P + (2 * c * c + 4 * s2) * eps)) ** 2
    B = (l + beta(th)) * P + E(-l - 1) + 4 * th / w ** 2 * m2
    out = Sq(2 * q * B / tau)
    if H:
        out += Sq(tau * (I(v0) + s2)) / I(H)
    return out


rows = [("long run", "6.4e-5", "0.4655", ("0.277093", "0.0421097", "0.0837079", "0.00122824", "1.50181"), False, False, None),
        ("centred", "2.6e-4", "0.4655", ("0.277064", "0.0421121", "0.083693", "0.00122846", "1.50232"), True, False, None),
        ("ef:thm:pos only", "2.7e-6", "0.0291", ("0.269095", "0.025217", "0.0618482", "0.00043964", "4.92938"), False, False, None),
        ("two-state", "1.7e-5", "0.4757", ("0.489071", "0.0616775", "0.0199138", "0.00416879", "3.99112"), False, True, None),
        ("ceiling H=100", "2.6e-6", "0.0280", ("0.267962", "0.0251336", "0.0613326", "0.000437523", "4.99263"), False, False, "100")]
for name, V, F, par, cent, jumps, H in rows:
    r = master(V, *par, cent, jumps, H, "2")
    chk(f"ve:tab {name}: right side at V={V} < {F}", hi(r) < mpf(F), show(r))


# ---- Gaussian tail by the erf series with an alternating remainder bound
def erf_iv(x, n=60):
    s, term = I(0), x
    for m in range(n):
        s += term / (2 * m + 1)
        term *= -x * x / (m + 1)
    rem = hi(abs(term)) / (2 * n + 1)
    return 2 / Sq(pi) * (s + I([-rem, rem]))


k = I("0.1")
vk = Sq(2 * k)
th, T, e0 = I("0.9"), I("2.52"), I("0.284")
sd = Sq(2 * (1 - E(-T / 2)))
piT = 1 - erf_iv(th / sd / Sq(I(2)))
Phi = e0 * (th - vk) * (piT - e0 * Sq(T) / 2)
Pimin = (th - vk) * piT ** 2 / (2 * Sq(T))
chk("ve:cor:ceiling (1-T/100) Phi >= 0.0283", lo(Phi * (1 - T / 100)) >= mpf("0.0283"), show(Phi * (1 - T / 100)))
chk("  F - 0.0003 >= 0.0280", lo(Phi * (1 - T / 100)) - mpf("0.0003") >= mpf("0.0280"))
chk("ve:tab row 3: Pi_min >= 0.0291 (theta=0.9, T=2.52)", lo(Pimin) >= mpf("0.0291"), show(Pimin))
u = E(Lg(4 * k / (pi * 2)) / 3)
Fc = (1 - u) ** I("1.5")
chk("ve:tab rows 1,2: F_c(2k/pi) > 0.4655", lo(Fc) > mpf("0.4655"), show(Fc))


# ---- sr:tab
def loss(T, N, eps, h, M):
    a, V0 = I("0.25"), I(2)
    T, N, eps, M = I(T), I(N), I(eps), I(M)
    cells = {"7.1": 71, "14.2": 142, "28.5": 285, "71.2": 712}[h[1]]
    h = I(h[0])
    gam = u * V0
    bet = Sq(1 - 2 * a * gam) / gam
    Phi_ = Fc
    T0 = -Lg(1 - u) / (2 * a)
    N1 = eps * (N - vk) - Phi_
    assert lo(N1) > 0
    m2 = V0
    r = Sq(m2) + N + vk
    d = 4 * cells * E(-M * M / (8 * bet ** 2 * E(2 * a * h) * V0))
    return (T0 * Phi_ / T + eps ** 2 * m2 / (4 * N1) + Sq(d) * (Sq(I(3)) * bet * V0 + eps * Sq(V0))
            + r * (bet * Sq(V0 * d) + eps * d) + M * (Sq(V0 * d) + r * d))


for eta, T, N, eps, M in (("0.20", "7.1", "10", "0.1", "16.7"), ("0.10", "14.2", "10", "0.1", "17.7"),
                          ("0.05", "28.5", "20", "0.05", "18.8"), ("0.02", "71.2", "20", "0.05", "20.0")):
    v = loss(T, N, eps, ("0.1", T), M)
    chk(f"sr:tab loss <= {eta}", hi(v) <= mpf(eta), show(v))
    v = loss(T, N, eps, ("0.1", T), str(mpf(M) - mpf("0.2")))
    print("       at M0-0.2 the loss is", nstr(hi(v), 6))

# ---- best-constant remarks
ell = I("1.57")
Vk = 2 * ell ** 2 / 3
r = (1 - 1 / ell) / (Vk * Lg(E(I(1)) + 1 / Vk))
chk("vf hidden order ratio 0.183..., 56/r<=305, 18/r<=98", mpf("0.183") <= lo(r) and hi(r) < mpf("0.184") and hi(56 / r) < 305 and hi(18 / r) < 98,
    show(r) + " " + show(56 / r) + " " + show(18 / r))
x = I("3.07")
r = (1 - Sq(4 / (pi * x))) / (x * Lg(E(I(1)) + 1 / x))
chk("ve linear rule ratio 0.104... at V=3.07k", mpf("0.104") <= lo(r) and hi(r) < mpf("0.105"),
    show(r) + " 56/r " + show(56 / r) + " 18/r " + show(18 / r))

# ---- vc:prop:two numbers
a, D = I("0.25"), Sq(I(2))
rT = (1 - E(-a * I("9.35"))) / 2
ee = I("0.1477")
P = ee * (D - vk) * (rT - ee * Sq(I("9.35")) / 2)
chk("vc:prop:two Phi >= 0.032 with eps=0.1477", lo(P) >= mpf("0.032"), show(P))
Fe = P / (1 - vk / (2 * D))
V = I("1.7e-4")
t, e = I("2.35e-6"), I("0.204")
rhs = Sq(2 * t / (1 - 2 * t)) + Sq(a * V * Lg(e / t) / (1 - e)) + Sq(V / (4 * D * D * e * (1 - e)))
chk("vc:prop:two ca:eq:three at V=1.7e-4 is violated", hi(rhs) < lo(Fe), show(rhs) + " F_e " + show(Fe))

# ---- cf constants
C = 6 * E(2 * Lg(I(4) / 27) / 3)
z = I("1.15")
K = Sq(3 * C / E(I(1))) * E(Lg(z) / 6) + 1 / (2 * Sq(z)) + I(2) / 3
chk("cf:thm:dep K<2.53 at zeta=1.15, C<1.68", hi(K) < mpf("2.53") and hi(C) < mpf("1.68"), show(K))
chk("  2/2.53^2>0.31, 1/(2 2.53^2)>0.078", 2 / mpf("2.53") ** 2 > mpf("0.31") and 1 / (2 * mpf("2.53") ** 2) > mpf("0.078"))
h1 = I("15.7") / (I(1) / 3 * I("16.7")) - Lg(I("16.7"))
h2 = I("3.92") / (I("0.5") * I("4.92")) - Lg(I("4.92"))
chk("cf:thm:all h(15.7)>0 (q=1/3), h(3.92)>0 (q=1/2)", lo(h1) > 0 and lo(h2) > 0, show(h1) + " " + show(h2))
k1 = 3 * E(2 * Lg(I("15.7")) / 3) / I("16.7")
k2 = 2 * Sq(I("3.92")) / I("4.92")
A = 2 * E(Lg(I(4)) / 3) * I("1.68") * I("1.13")
B = 4 * Sq(I(2)) * I("0.805")
chk("cf kappa1<1.13, kappa2<0.805, roots 6.03, 4.56", hi(k1) < mpf("1.13") and hi(k2) < mpf("0.805") and hi(A) < mpf("6.03") and hi(B) < mpf("4.56"),
    " ".join(show(v) for v in (k1, k2, A, B)))
for name, c, F in (("general", "0.078", "0.0016"), ("centred", "0.31", "0.0067")):
    v = I(c) * k * Fc ** 2
    chk(f"cf benchmark {name} >= {F}", lo(v) >= mpf(F), show(v))

print("failures:", len(bad), bad)
sys.exit(1 if bad else 0)
