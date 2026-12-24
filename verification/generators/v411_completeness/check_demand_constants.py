"""The five interval-arithmetic inequalities in the proof of Theorem N11.6 (capacity on demand).
Outward-rounded arithmetic (mpmath.iv). Exit status 0 if all five hold."""
import sys
from mpmath import iv

iv.dps = 40
I = lambda x: iv.mpf(x)
ok = True


def report(name, value, bound):
    global ok
    good = bool(value < I(bound))
    ok &= good
    print(f"{name}: upper end {float(value.b):.6f} < {bound}: {good}")


# (i)  C(L) at general (f, f') = (2, 1/16) and centred (1/2, 1/4) profiles
for name, L, d2, c, k, e, f, fp, bound in (
        ("(i) general", "3.46", "0.05", "0.496", "0.36", "0.152", "2", "0.0625", "8.37"),
        ("(i) centred", "2.31", "1.42", "0.542", "0.331", "0.148", "0.5", "0.25", "3.13")):
    L, d2, c, k, e, f, fp = map(I, (L, d2, c, k, e, f, fp))
    l2 = L + d2
    s = c / iv.sqrt(2 * l2)
    A = 1 / (2 * k)
    A1 = (1 + e) * A
    B = iv.sqrt(2 * L)
    d = 1 - k / iv.sqrt(2 * iv.pi) - c
    assert bool(d > 0) and bool(B > 2 * A1 * d)
    C = iv.exp(fp * s * s) / (s * L) * (f * B / (4 * d * (1 - A1 * d / B))
                                        + (B * c / l2 + A * (1 + 1 / e) * (c / l2) ** 2) * iv.exp(-d2) + k / 2)
    report(name, C, bound)

# (ii)  factor of sqrt(PL) at L = 2.55, where P < 1/(4L)
L, lam, k = I("2.55"), I("1.1"), I("0.667")
B, A, d, P = iv.sqrt(2 * L), 1 / (2 * k), 1 - k / iv.sqrt(2 * iv.pi), 1 / (4 * I("2.55"))
assert bool(d > 0) and bool(B > 2 * A * d)
F = iv.exp(lam * P / 8) / iv.sqrt(2 * lam * L) * ((2 + 2 * lam) * B / (4 * d * (1 - A * d / B)) + k / 2)
report("(ii)", F, "1.98")

# (iii)
for name, V, l1, l2, c, k, e, fp in (
        ("(iii) general", "0.024", "3.106", "4.41", "0.537", "0.3126", "0.13", "0.0625"),
        ("(iii) centred", "0.0238", "3.131", "4.433", "0.5336", "0.314", "0.128", "0.25")):
    V, l1, l2, c, k, e, fp = map(I, (V, l1, l2, c, k, e, fp))
    s = c / iv.sqrt(2 * l2)
    A = 1 / (2 * k)
    A1 = (1 + e) * A
    B = iv.sqrt(2 * l1)
    d = 1 - k / iv.sqrt(2 * iv.pi) - c
    assert bool(d > 0) and bool(B > 2 * A1 * d)
    R = iv.exp(fp * s * s) / s * (B * B / (4 * d * (B - A1 * d)) * V
                                  + (B * c / l2 + A * (1 + 1 / e) * (c / l2) ** 2) * iv.exp(-l2) + k / 2 * iv.exp(-l1))
    report(name, R, "0.398")

sys.exit(0 if ok else 1)
