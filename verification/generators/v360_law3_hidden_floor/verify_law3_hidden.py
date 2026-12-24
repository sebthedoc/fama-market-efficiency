#!/usr/bin/env python3
"""Checks for law3_hidden_center.tex. Single process, needs numpy and mpmath.

1  constant H*, its maximiser, and a certified upper bound (interval arithmetic)
2  universal floor L_*, pool floors L_N, Poisson floor, ordering
3  symmetric and asymmetric three-player hidden-entry profiles (one auction, quadrature)
4  one-auction equilibria with one potential insider against the floor
"""
import sys
if not __debug__:
    sys.exit("run without -O: the tests of this program are assert statements")
import numpy as np
from mpmath import mp, iv, mpf, log, sqrt, findroot

mp.dps = 40
iv.dps = 50
FAIL = []


def check(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok:
        FAIL.append(name)


# ---------- frontier function (parametrised by c > -1) ----------
def I0(c): return (c - log(1 + c)) / c**2 if c else mpf(1) / 2
def I1(c): return (log(1 + c) - c / (1 + c)) / c**2 if c else mpf(1) / 2
def I2(c): return (c - 2 * log(1 + c) + c / (1 + c)) / c**3 if c else mpf(1) / 3


# ---------- 1. the constant ----------
c_s = findroot(lambda c: I1(c) + 2 * c * I2(c), mpf("-0.645"))
u_s = -1 / (2 * c_s)
H_s = -I0(c_s) / (2 * c_s)
e_s = sqrt(2 * I0(c_s) * (1 + c_s * u_s))
print(f"c*={mp.nstr(c_s,20)} u*={mp.nstr(u_s,20)}\nH*={mp.nstr(H_s,20)} "
      f"e*={mp.nstr(e_s,20)} z_1/3={mp.nstr(sqrt(1.5*H_s),12)}")
check("u* = I2/I1 at c*", abs(u_s - I2(c_s) / I1(c_s)) < mpf("1e-30"))
check("H* = e*^2 u*", abs(H_s - e_s**2 * u_s) < mpf("1e-30"))

# H(c)=Phi^2*u, Phi^2 increasing and u decreasing in c on (-1,0], so on [a,b]
# H <= Phi^2(b) u(a).  Branch and bound with outward rounding.


def iv_parts(c):
    c = iv.mpf(c)
    L = iv.log(1 + c)
    i0 = (c - L) / c**2
    i1 = (L - c / (1 + c)) / c**2
    i2 = (c - 2 * L + c / (1 + c)) / c**3
    return 2 * i0**2 / i1, i2 / i1


def certify(target):
    lo, hi = mpf(-1) + mpf("1e-9"), mpf("-1e-6")
    # left tail: H <= Phi^2(lo); right tail: H <= u(hi) since Phi <= 1
    if not (iv_parts(lo)[0].b < target and iv_parts(hi)[1].b < target):
        return False, 0
    stack, n = [(lo, hi)], 0
    while stack:
        a, b = stack.pop()
        n += 1
        if (iv_parts(b)[0] * iv_parts(a)[1]).b < target:
            continue
        if b - a < mpf("1e-8") or n > 200000:
            return False, n
        m = (a + b) / 2
        stack += [(a, m), (m, b)]
    return True, n


ok, cells = certify(iv.mpf("0.72790").a)  # lower endpoint of the decimal: outward rounding
check(f"certified H* < 0.72790 ({cells} cells)", ok)
check("H* > 0.72788 (point value)", H_s > mpf("0.72788"))


# ---------- 2. floors ----------
def u_plus(e):
    """largest u with Phi(u)=e (branch c in (-1,0])"""
    e = mpf(e)
    if e >= 1:
        return mpf(2) / 3
    a, b = mpf(-1), mpf(0)
    for _ in range(100):
        m = (a + b) / 2
        if 2 * I0(m)**2 / I1(m) > e * e:
            b = m
        else:
            a = m
    m = (a + b) / 2
    return I2(m) / I1(m)


def L_star(z):
    z = mpf(z)
    return 1 - u_plus(z) if z <= e_s else 1 - H_s / z**2


def V_min(z):
    z = mpf(z)
    a, b = mpf(-1) + mpf("1e-25"), mpf("1e9")
    for _ in range(200):
        m = (a + b) / 2 if b < 1 else sqrt((a + 1) * (b + 1)) - 1
        U = I2(m) / I1(m)
        Phi = sqrt(2 / I1(m)) * I0(m)
        if Phi >= z * U:      # feasible: move to larger U (smaller c)
            b = m
        else:
            a = m
    return 1 - I2(b) / I1(b)


# vectorised table of Phi on the upper and lower branch for grid work
mp.dps = 30
_cs = np.concatenate([-1 + np.logspace(-14, 0, 3000)[:-1], np.logspace(-6, 7, 3000)])
_U = np.array([float(I2(mpf(float(c))) / I1(mpf(float(c)))) for c in _cs])
_P = np.array([float(sqrt(2 / I1(mpf(float(c)))) * I0(mpf(float(c)))) for c in _cs])
_o = np.argsort(_U)
_U, _P = np.r_[0, _U[_o], 1], np.r_[0, _P[_o], 0]
mp.dps = 40
_up = _U >= 2 / 3
_eu, _uu = _P[_up][::-1], _U[_up][::-1]
_o = np.argsort(_eu)
_eu, _uu = _eu[_o], _uu[_o]


def L_pool(z, entrants):
    """1 - sup A u_+(z M(A)/sqrt A) over A with z M(A) <= sqrt A"""
    A = np.linspace(1e-7, 1 - 1e-12, 400001)
    e = z * entrants(A) / np.sqrt(A)
    m = e <= 1
    return 1 - np.max(A[m] * np.interp(e[m], _eu, _uu))


def pool(N): return lambda A: N * (1 - (1 - A)**(1.0 / N))
def poisson(A): return -np.log1p(-A)


print("\n z      V_min    L_*      L_2      L_3      L_10     L_Poisson")
rows = []
for z in [0.25, 0.5, 0.75, 0.9, 1.0, 1.25, 1.5, 2.0]:
    r = [float(V_min(z)), float(L_star(z))] + [L_pool(z, pool(N)) for N in (2, 3, 10)] + [L_pool(z, poisson)]
    rows.append(r)
    print(f"{z:5.2f} " + " ".join(f"{x:8.4f}" for x in r))
    check(f"ordering at z={z}", all(r[i] <= r[i + 1] + 2e-5 for i in range(5)))
    check(f"L_* equals the one-player grid floor at z={z}", abs(L_pool(z, pool(1)) - r[1]) < 2e-4)
check("paper values V_min(0.5)=0.0228, V_min(1)=0.1314",
      abs(rows[1][0] - 0.0228) < 6e-5 and abs(rows[4][0] - 0.1314) < 6e-5)
check("paper values L_2(1)=0.518, L_3(1)=0.556",
      abs(rows[4][2] - 0.518) < 1e-3 and abs(rows[4][3] - 0.556) < 1e-3)

# ---------- 3. asymmetric pools, one auction, s = Sigma0 = 1 ----------
gv, gw = np.polynomial.hermite_e.hermegauss(80)
gw = gw / gw.sum()
y = np.linspace(-30, 30, 6001)
dy = y[1] - y[0]
phi = lambda t: np.exp(-t * t / 2) / np.sqrt(2 * np.pi)
rng = np.random.default_rng(7)
worst_front, worst_floor, kept = np.inf, np.inf, 0
for trial in range(300):
    N = 3
    ps = rng.uniform(0.02, 1.0, N) if trial % 3 else np.full(N, rng.uniform(0.02, 1))
    a = rng.uniform(0.05, 2.5, N)
    b = rng.uniform(0, 0.3, N) * (trial % 2)
    xs = np.array([a[i] * gv + b[i] * np.tanh(2 * gv) * (1 + i) for i in range(N)]) / np.sqrt(N)
    D = 10 ** rng.uniform(-3, 0)
    q = np.exp(-D)
    f = np.zeros_like(y)
    num = np.zeros_like(y)
    dens = []
    for S in range(2**N):
        pr, X = 1.0, np.zeros_like(gv)
        for i in range(N):
            if S >> i & 1:
                pr *= ps[i]
                X = X + xs[i]
            else:
                pr *= 1 - ps[i]
        K = phi(y[:, None] - X[None, :])
        f += pr * (K @ gw)
        num += pr * (K @ (gw * gv))
        dens.append((pr, K))
    P = num / np.maximum(f, 1e-300)
    W = np.zeros(N)
    for i in range(N):
        cond = sum(pr * K for S, (pr, K) in enumerate(dens) if S >> i & 1) / ps[i]
        EP = (P @ cond) * dy
        W[i] = q * np.sum(gw * xs[i] * (gv - EP))
    U = q * np.sum(P * P * f) * dy
    A = 1 - np.prod(1 - ps)
    Gmax = np.sqrt(1 / (2 * D))
    Pi = float(np.dot(ps, W))
    Phi = np.interp(min(U / A, 1), _U, _P)
    worst_front = min(worst_front, np.sqrt(A) * Phi - Pi / Gmax)
    k = W.min()
    if k > 0:                       # entry rational at cost k
        kept += 1
        z = k / Gmax
        worst_floor = min(worst_floor, (1 - U) - L_pool(z, pool(1)))
    assert A - 1e-12 <= ps.sum() <= N * (1 - np.prod(1 - ps)**(1 / N)) + 1e-12
check(f"frontier with absence, 300 profiles (min slack {worst_front:.2e})", worst_front > -1e-7)
check(f"universal floor on asymmetric profiles, {kept} rational (min margin {worst_floor:.3f})",
      kept > 50 and worst_floor > -1e-6)

# the pool floor L_N needs symmetry: an asymmetric pool can have E[n] near P(n>=1)
pa = np.array([0.6, 1e-6, 1e-6])
check("asymmetric pool has E[n] < N(1-(1-A)^(1/N))",
      pa.sum() < 3 * (1 - np.prod(1 - pa)**(1 / 3)) - 0.1)

# ---------- 4. one-auction equilibria, N = 1 ----------
x = np.arange(-9, 9.0001, 0.005)
v = np.linspace(-4, 4, 161)
pv = phi(v)
pv /= pv.sum()
Kx = phi(y[:, None] - x[None, :])
print("\n p    D      z      Vbar    L_*(z)")
for p in (0.2, 0.5, 0.8, 1.0):
    xi = v.copy()
    for it in range(400):
        K = phi(y[:, None] - xi[None, :])
        P = p * (K @ (pv * v)) / ((1 - p) * phi(y) + p * (K @ pv))
        Q = (P @ Kx) * dy
        val = x[:, None] * (v[None, :] - Q[:, None])
        br = x[val.argmax(0)]
        gap = np.max(np.abs(br - xi)[np.abs(v) <= 2.5])
        if gap < 0.011:
            break
        xi = 0.7 * xi + 0.3 * br
    Ew = float(np.sum(pv * val.max(0)))
    EP2 = float(np.sum(P * P * ((1 - p) * phi(y) + p * (K @ pv))) * dy)
    for D in (0.05, 0.3, 1.0):
        q = np.exp(-D)
        z = q * Ew * np.sqrt(2 * D)
        Vb = 1 - q * EP2
        print(f"{p:4.1f} {D:5.2f} {z:6.3f} {Vb:7.4f} {float(L_star(z)):7.4f}")
        check(f"floor, one-auction equilibrium p={p} D={D}", Vb >= float(L_star(z)))
    print(f"     best-response gap {gap:.4f} after {it+1} iterations, E w = {Ew:.4f}")

print("\nFAILURES:", FAIL if FAIL else "none")
raise SystemExit(bool(FAIL))
