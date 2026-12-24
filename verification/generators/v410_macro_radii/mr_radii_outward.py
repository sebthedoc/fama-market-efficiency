#!/usr/bin/env python3
"""
mr_radii_outward.py

Evaluation in binary64, with rounding errors bounded a priori and added
outward, of the constants of Theorems mr:thm:criterion and
mr:thm:radii (symmetric one-shot n-insider Gaussian auction): for each pair
(n, r), with r read as an exact decimal, it returns upper bounds for
Upsilon_0(n), C_S(n), C_Q(n, r) and checks
    chi_n(r) = Upsilon_0 / sqrt(n) * (C_S + C_Q) * r < 1.

ROUNDING CONTRACT.  The only assumptions are
 (A1) IEEE-754 binary64 with round-to-nearest for + - * / and sqrt
      (ldexp, frexp, rint, abs, max, min are exact);
 (A2) the matrix products of numpy/BLAS are conventional O(m n k) sums of
      products (any summation order, with or without fused multiply-add);
 (A3) mpmath.iv encloses scalar + - * / sqrt exp log and pi; the conversion of
      an interval endpoint to binary64 (mp.mpf, then float) is off by less than
      one unit in the last place, which fhi and flo cover by stepping one float
      outward.
Hypothesis (H), the tail conditions and the self-test are tested by require(),
which raises; none of them depends on assert, so python -O changes nothing.
No accuracy assumption is made on libm: exp, log and asinh are evaluated by the
series below with explicit error bounds, and Gaussian cell masses by the
midpoint rule with its second-derivative remainder (no erf or erfc).

How each kind of operation is made one-sided (u = 2^-53).
 * Nonnegative expressions built from upper bounds with m rounded operations
   have relative error at most m u / (1 - m u); G = 1 + 1e-13 covers m <= 800.
 * Sums and matrix products of at most 10^5 nonnegative terms: GS = 1 + 2e-11.
 * Expressions with cancellation: value + 1e-14 * (sum of the absolute values of
   the terms) before the modulus is taken (fewer than 60 operations each).
 * Single operations: up(x) = x + |x| 2^-50 + 1e-300, dn(x) likewise.
 * Irrational and decimal parameters are intervals from mpmath.iv.

Usage:  python3 mr_radii_outward.py                (the eight printed pairs)
        python3 mr_radii_outward.py --cases 1:0.10 2:0.045
"""
import argparse
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view
from scipy.ndimage import maximum_filter1d
import mpmath as mp

iv = mp.iv
iv.dps = 40

WORKERS = 3
G = 1.0 + 1e-13      # nonnegative expression chains
GS = 1.0 + 2e-11     # long sums and matrix products
CE = 1e-14           # cancellation: multiple of the sum of magnitudes
_E = 2.0 ** -50
_TINY = 1e-300


def require(cond, msg="a condition of the certificate failed"):
    if not cond:
        raise RuntimeError(msg)


def up(x):
    return x + np.abs(x) * _E + _TINY


def dn(x):
    return x - np.abs(x) * _E - _TINY


def fhi(x):
    """float >= upper end of an mpmath interval"""
    return math.nextafter(float(mp.mpf(x.b)), math.inf)


def flo(x):
    return math.nextafter(float(mp.mpf(x.a)), -math.inf)


# --------------------------------------------------------------------------
# elementary functions with proven error bounds
# --------------------------------------------------------------------------
_LN2HI = 6.93147180369123816490e-01      # 32 trailing zero bits, so k*LN2HI is exact
_LN2LO = 1.90821492927058770002e-10
_INVLN2 = 1.44269504088896338700e+00
_EXPC = [1.0 / math.factorial(k) for k in range(14)]


def exp_up(x):
    """Upper bound for exp(x), x <= 700.  Reduction x = k ln2 + t, |t| < 0.35;
    Taylor polynomial of degree 13 (remainder < 1e-17); total relative error
    < 5e-15, covered by the factor 1 + 2e-14."""
    x = np.asarray(x, dtype=np.float64)
    require(x.size == 0 or float(x.max()) <= 700.0)
    xc = np.maximum(x, -690.0)           # exp is increasing: clipping from below is upward
    k = np.rint(xc * _INVLN2)
    t = (xc - k * _LN2HI) - k * _LN2LO
    p = np.full_like(t, _EXPC[13])
    for c in _EXPC[12::-1]:
        p *= t
        p += c
    return np.ldexp(p * (1.0 + 2e-14), k.astype(np.int64))


def _log(x):
    """log(x) for x > 0, finite, normal.  |error| <= 4e-15 (1 + |log x|).
    log m = 2 atanh((m-1)/(m+1)), m in [1/sqrt2, sqrt2], series to t^21."""
    m, e = np.frexp(x)
    low = m < 0.7071067811865476
    m = np.where(low, 2 * m, m)
    e = np.where(low, e - 1, e)
    t = (m - 1.0) / (m + 1.0)
    t2 = t * t
    s = np.full_like(t, 1.0 / 21)
    for j in range(19, 0, -2):
        s *= t2
        s += 1.0 / j
    return e * _LN2HI + (2 * t * s + e * _LN2LO)


def log_up(x):
    v = _log(x)
    return v + 4e-15 * (1 + np.abs(v))


def asinh_err(x):
    """(value, absolute error bound) of asinh(x) = sign(x) log(|x| + sqrt(1 + x^2))."""
    v = _log(np.abs(x) + np.sqrt(1.0 + x * x))
    return np.copysign(v, x), 1e-14 * (1 + np.abs(v))


def absdiff_asinh_up(a, b):
    va, ea = asinh_err(a)
    vb, eb = asinh_err(b)
    return up(np.abs(va - vb) + ea + eb)


# --------------------------------------------------------------------------
# parameters
# --------------------------------------------------------------------------
class Par:
    def __init__(self, n, r_str):
        self.n = n
        self.r_str = r_str
        N = iv.mpf(n)
        R = iv.mpf(r_str)
        SN = iv.sqrt(N)
        self.R, self.SN = R, SN
        BETA, LAM, VS = 1 / SN, SN / (N + 1), 1 / iv.sqrt(N + 1)
        MUB, CR = LAM * N * R, R * SN
        A1 = SN + N * N * R
        B2 = SN + 2 * N * SN + N * N * R
        self.r_hi, self.r_lo = fhi(R), flo(R)
        self.sn_hi, self.sn_lo = fhi(SN), flo(SN)
        self.sn = float(mp.mpf(SN.mid))
        self.beta_hi = fhi(BETA)
        self.beta = float(mp.mpf(BETA.mid))
        self.lam_hi, self.lam_lo = fhi(LAM), flo(LAM)
        self.lam = float(mp.mpf(LAM.mid))
        self.vs_hi, self.vs_lo = fhi(VS), flo(VS)
        self.vs = float(mp.mpf(VS.mid))
        self.mub = fhi(MUB)
        self.cr = fhi(CR)
        self.a1 = fhi(A1)
        self.b2 = fhi(B2)
        # hypothesis (H) of the criterion, and the majorants' requirement
        require((R * SN).b < mp.mpf('0.5'))
        require((2 * R * B2).b <= ((N + 1) / 2 - iv.mpf(1) / 20).a, "radius too large")


INV_SQRT_2PI = fhi(1 / iv.sqrt(2 * iv.pi))


def upsilon0(n):
    """Closed-form bound on ||(I - M)^{-1}|| on L^2(gamma), in interval arithmetic."""
    N = iv.mpf(n)
    al = N / (N + 1)
    mu2 = al * (N * N - 4) / (N + 1) ** 2
    tau2 = al * abs(N - 2) * iv.sqrt(2) / (N + 1) ** 2
    t1, t2 = iv.mpf(3) / 8, iv.mpf(n - 2) / (n + 2)
    th = t1 if t1.a >= t2.b else t2
    mu2p = mu2 if n > 2 else iv.mpf(0)
    Up = 1 / ((1 - mu2p) * (1 - th))
    a = (N + 1) * tau2 * Up
    S = (N + 1) ** 2 + a * a + Up * Up
    even = iv.sqrt((S + iv.sqrt(S * S - 4 * (N + 1) ** 2 * Up * Up)) / 2)
    odd = (N + 1) / (2 * (1 - th))
    return max(fhi(even), fhi(odd))


def gauss_mass_up(tlo, thi):
    """Upper bound for the standard Gaussian mass of [tlo, thi] (tlo <= thi):
    midpoint rule plus h^3/24 * sup (phi'')_+ ."""
    m = 0.5 * (tlo + thi)
    h = up(2 * up(np.maximum(m - tlo, thi - m)))
    h = np.maximum(h, 0.0)
    amin = np.maximum(dn(np.abs(m) - 0.5 * h), 0.0)
    amax = up(np.abs(m) + 0.5 * h)
    peak = exp_up(-dn(0.5 * dn(amin * amin)))
    mid = exp_up(-dn(0.5 * dn(m * m)))
    curv = np.maximum(up(up(amax * amax) - 1.0), 0.0)
    return (INV_SQRT_2PI * (h * mid + h * h * h / 24.0 * curv * peak)) * G + _TINY


# --------------------------------------------------------------------------
# C_S : shift constant
# --------------------------------------------------------------------------
def C_S(n):
    N = iv.mpf(n)
    SN = iv.sqrt(N)
    c = N * SN / (N + 1)
    tau2 = (2 * N + 1) / (N + 1) ** 2
    tau = iv.sqrt(tau2)
    a1 = N * N / (N + 1) ** 2
    a2 = c
    a3 = N * N * SN / (N + 1) ** 3
    b1 = (N + 1) / N * (a1 - a2 * c)
    q0 = (N + 1) / N * a1 * c + (2 * a1 * c - a2 * c * c) / N
    q1 = -(N + 1) / N * a3 * c / tau2
    q2 = a1 * c * c / (N * tau2)
    q3 = -a3 * c * c / (N * tau2 * tau2)
    mid = lambda z: float(mp.mpf(z.mid))
    mag = lambda z: max(abs(flo(z)), abs(fhi(z)))
    m0_, m1_, m2_, m3_, t2m = mid(q0), mid(q1), mid(q2), mid(q3), mid(tau2)
    Q0, Q1, Q2, Q3, B1 = mag(q0), mag(q1), mag(q2), mag(q3), mag(b1)
    T2, c_lo, c_hi, tau_lo, tau_hi = fhi(tau2), flo(c), fhi(c), flo(tau), fhi(tau)

    X0 = 300.0
    Xi = 9.5 * fhi(tau)
    nxi = 2400
    xe = np.linspace(-Xi, Xi, nxi + 1)
    xl, xh = xe[:-1], xe[1:]
    xc = 0.5 * (xl + xh)
    xw = up(np.maximum(xc - xl, xh - xc))                  # half width
    tl = dn(np.minimum(xl / tau_lo, xl / tau_hi))
    th = up(np.maximum(xh / tau_lo, xh / tau_hi))
    mass = gauss_mass_up(tl, th)
    xiabs = np.maximum(np.abs(xl), np.abs(xh))
    edges = np.concatenate([np.arange(0, 12, 0.004), np.arange(12, X0 + 0.025, 0.05)])
    require(edges[0] == 0.0 and edges[-1] >= X0 - 1e-9)
    edges[-1] = max(edges[-1], X0)
    best, arg = 0.0, 0.0
    for i0 in range(0, len(edges) - 1, 400):
        el = edges[i0:i0 + 400][:len(edges) - 1 - i0][:, None]
        eh = edges[i0 + 1:i0 + 401][:, None]
        el = el[:eh.shape[0]]
        xm = 0.5 * (el + eh)
        hx = up(np.maximum(xm - el, eh - xm))
        xx = xc[None, :]
        pc = m0_ * xm + m1_ * xx + m2_ * xm * xm * xx + m3_ * xm * (xx * xx - t2m)
        perr = CE * (Q0 * xm + Q1 * np.abs(xx) + Q2 * xm * xm * np.abs(xx) + Q3 * xm * (xx * xx + T2))
        Dx = (Q0 + 2 * Q2 * eh * xiabs[None, :] + Q3 * (xiabs[None, :] ** 2 + T2)) * G
        Dxi = (Q1 + Q2 * eh * eh + 2 * Q3 * eh * xiabs[None, :]) * G
        pabs = (np.abs(pc) + perr + hx * Dx + xw[None, :] * Dxi) * G
        tlo = dn(dn(c_lo * el) + xl[None, :])
        thi = up(up(c_hi * eh) + xh[None, :])
        tmin = np.where((tlo <= 0) & (thi >= 0), 0.0, np.minimum(np.abs(tlo), np.abs(thi)))
        jw2 = dn(1.0 + dn(tmin * tmin))
        val = (mass[None, :] * (B1 / dn(np.sqrt(jw2)) + pabs / jw2) * G).sum(axis=1) * GS
        k = int(np.argmax(val))
        if val[k] > best:
            best, arg = float(val[k]), float(xm[k, 0])

    Xi_, X = iv.mpf(Xi), iv.mpf(X0)
    B1i = iv.mpf(B1)
    q0i, q1i, q2i, q3i = (iv.mpf(Q0), iv.mpf(Q1), iv.mpf(Q2), iv.mpf(Q3))
    # |xi| > Xi: P <= 2 (tau/Xi) phi(Xi/tau) (Mills), then Cauchy-Schwarz
    a = Xi_ / tau
    ptail = 2 / a * iv.exp(-a * a / 2) / iv.sqrt(2 * iv.pi)
    al_ = (q0i + q3i * tau2) * X
    be_ = q1i + q2i * X * X
    ga_ = q3i * X
    xi_tail = B1i * ptail + iv.sqrt(3 * (al_ ** 2 + be_ ** 2 * tau2 + 3 * ga_ ** 2 * tau2 ** 2)) * iv.sqrt(ptail)
    interior = fhi(iv.mpf(best) + xi_tail)
    # |x| >= X0, eps = 1/8
    eps = iv.mpf(1) / 8
    m0 = c * X
    Eabs = tau * iv.sqrt(2 / iv.pi)
    t1 = B1i * (1 / ((1 - eps) * m0) + iv.exp(-(eps * m0) ** 2 / (2 * tau2)))
    t2 = (q2i * Eabs + (q0i + q3i * iv.sqrt(2) * tau2) / X + q1i * Eabs / X ** 2) / ((1 - eps) * c) ** 2
    kk = (eps * c) ** 2 / (4 * tau2)
    require((kk * X * X).a > 2, "x-tail bound must be decreasing beyond X0")
    t3 = 2 * iv.sqrt(X ** 2 * q0i ** 2 + q1i ** 2 * tau2 + X ** 4 * q2i ** 2 * tau2
                     + 2 * X ** 2 * q3i ** 2 * tau2 ** 2) * iv.exp(-kk * X * X)
    xtail = fhi(t1 + t2 + t3)
    return max(interior, xtail), dict(interior=interior, argmax=arg, xtail=xtail, xi_tail=fhi(xi_tail))


# --------------------------------------------------------------------------
# flat-top Gaussian and global majorants
# --------------------------------------------------------------------------
def gsharp_mass(P, lo, hi):
    """Upper bound for the integral of gamma((|z| - mub)_+) over cells not straddling 0."""
    a = np.minimum(np.abs(lo), np.abs(hi))
    b = np.maximum(np.abs(lo), np.abs(hi))
    flat = np.clip(up(np.minimum(b, P.mub) - np.minimum(a, P.mub)), 0, None)
    d_a = np.maximum(dn(a - P.mub), 0.0)
    d_b = np.maximum(up(b - P.mub), 0.0)
    ta = dn(d_a / P.vs_hi)
    tb = up(d_b / P.vs_lo)
    return (INV_SQRT_2PI / P.vs_lo * flat + gauss_mass_up(ta, tb)) * G + _TINY


def gamma_tail(P, Z, extra=0):
    """Upper bound for 2 int_Z^infty e^{extra (x - mub)} e^{Gamma(x)} gamma^sharp(x) dx."""
    R, VS, MUB = P.R, 1 / iv.sqrt(iv.mpf(P.n) + 1), iv.mpf(P.mub)
    a1, b2 = iv.mpf(P.a1), iv.mpf(P.b2)
    T0 = iv.mpf(Z) - MUB
    al = 1 / (2 * VS ** 2) - R * b2
    be = R * a1 + 2 * R * b2 * MUB + extra
    c0 = R * a1 * MUB + R * b2 * MUB ** 2
    require((2 * al * T0).a > (be + 1).b)
    return fhi(2 / (iv.sqrt(2 * iv.pi) * VS) * iv.exp(c0 - al * T0 * T0 + be * T0) / (2 * al * T0 - be))


def crude_constants(P):
    R, VS, MUB = P.R, 1 / iv.sqrt(iv.mpf(P.n) + 1), iv.mpf(P.mub)
    a1, b2 = iv.mpf(P.a1), iv.mpf(P.b2)
    al = 1 / (2 * VS ** 2) - R * b2
    be = MUB / VS ** 2 + R * a1
    pref = 2 / (iv.sqrt(2 * iv.pi) * VS) * iv.sqrt(iv.pi / al)
    I = fhi(pref * iv.exp(be * be / (4 * al)))
    gstar = I
    estar = fhi(iv.exp(iv.mpf(gstar)) * (1 + MUB) * pref * iv.exp((be + 1) ** 2 / (4 * al)))
    return I, gstar, estar


def cP_const(P, estar):
    n = iv.mpf(P.n)
    R, SN, MUB = P.R, P.SN, iv.mpf(P.mub)
    LAM = SN / (n + 1)
    return fhi(n / 2 * (n * (LAM * SN * (n + 1) * (1 + MUB) ** 2 + (1 + MUB)) + (1 + MUB) * SN / R
                        + iv.mpf(estar) * SN / R + n * (1 + MUB)))


def log_Bstar(P, yabs, zabs, I, estar):
    """Upper bound for the logarithm of the global majorant B_*(y, z)."""
    n = P.n
    kap = up(yabs / (n + 1) + P.sn_hi * zabs + n * P.r_hi) * G
    zz = up(zabs + P.mub)
    Gam = P.r_hi * (P.a1 * zabs + P.b2 * zabs * zabs) * G
    br = (n * (P.lam_hi * kap * (1 + (n + 1) * zz * zz) + zz) + zz * kap / P.r_lo + estar * kap / P.r_lo
          + n * zz * zabs) * G
    return up(Gam + log_up(n / 2.0 * I * br * G))


# --------------------------------------------------------------------------
# B table
# --------------------------------------------------------------------------
_G = {}


def _edges(Zm, h):
    nc = int(round(2 * Zm / h))
    e = -Zm + h * np.arange(nc + 1)
    # 0 is made an edge (if nc is odd this moves the edge at -h/2...-h there);
    # any increasing sequence of edges that contains 0 is an admissible grid
    e[nc // 2] = 0.0
    require(np.all(np.diff(e) > 0))
    return e


def _init_table(n, r_str, Zm, hz, hzp):
    P = Par(n, r_str)
    ze = _edges(Zm, hz)
    pe = _edges(Zm, hzp)
    Z_end = float(min(-pe[0], pe[-1]))
    _G.update(P=P, Zm=Zm, hz=hz, ze=ze, zl=ze[:-1].copy(), zh=ze[1:].copy(), pl=pe[:-1].copy(), ph=pe[1:].copy())
    _G["mass"] = gsharp_mass(P, _G["pl"], _G["ph"])
    _G["T0"] = gamma_tail(P, Z_end, 0)
    _G["T1"] = up((1 + 2 * P.mub) * gamma_tail(P, Z_end, 1)) * G
    J = int(math.ceil(P.mub / hz)) + 1
    _G["J"] = J
    require((len(ze) - 1) % 2 == 0)
    nz = len(ze) - 1
    ge = -Zm - J * hz + hz * np.arange(nz + 2 * J + 1)
    _G["gl"], _G["gh"] = ge[:-1].copy(), ge[1:].copy()


def _A_sup(slo, shi, zstar):
    """sup over s in [slo, shi] of |asinh(s + z) - asinh(s)| at fixed z = zstar."""
    s0 = np.clip(-0.5 * zstar, slo, shi)
    return absdiff_asinh_up(s0 + zstar, s0)


def _A2_sup(slo, shi, a, b):
    s0 = np.clip(-0.5 * (a + b), slo, shi)
    return absdiff_asinh_up(s0 + a, s0 + b)


def _table_row(args):
    slo, shi = args
    P = _G["P"]
    n = P.n
    r, rl, sn, mub = P.r_hi, P.r_lo, P.sn, P.mub
    zl, zh, pl, ph = _G["zl"], _G["zh"], _G["pl"], _G["ph"]
    zabs = np.maximum(np.abs(zl), np.abs(zh))
    pabs = np.maximum(np.abs(pl), np.abs(ph))
    zstar = np.where(np.abs(zl) > np.abs(zh), zl, zh)
    pstar = np.where(np.abs(pl) > np.abs(ph), pl, ph)
    Az = _A_sup(slo, shi, zstar)
    Ap = _A_sup(slo, shi, pstar)

    def labs(lo, hi):
        out = 0.0
        for s in (slo, shi):
            for z in (lo, hi):
                v = P.sn_hi * (np.abs(s - n * z) + CE * (abs(s) + n * np.abs(z)))
                out = np.maximum(out, v * G)
        return out
    lz = labs(zl, zh)
    lp = labs(pl, ph)
    Gp = (r * Ap * (lp + n * n * r) + 0.5 * n * n * r * r * Ap * Ap) * G
    gbar = up(float((_G["mass"] * Gp).sum()) * GS + _G["T0"])
    eGp1 = up(exp_up(Gp) - 1.0)                                   # >= expm1(Gp)
    ebar = float(exp_up(gbar)) * (float((_G["mass"] * (pabs + mub) * eGp1).sum()) * GS + _G["T1"]) * G
    A2 = np.maximum(_A2_sup(slo, shi, zh[:, None], pl[None, :]), _A2_sup(slo, shi, zl[:, None], ph[None, :]))
    dz = n * P.sn_hi * up(np.maximum(np.abs(zh[:, None] - pl[None, :]), np.abs(ph[None, :] - zl[:, None]))) * G
    br1 = (lz[:, None] + n * n * r) * A2 + dz * Ap[None, :]
    br2 = (lp[None, :] + n * n * r) * A2 + dz * Az[:, None]
    dG = r * (np.minimum(br1, br2) * G + 0.5 * n * n * r * A2 * (Az[:, None] + Ap[None, :])) * G
    D = up(exp_up(dG) - 1.0) @ _G["mass"]
    D = (D * GS + exp_up(r * (P.a1 * zabs + P.b2 * zabs * zabs) * G) * _G["T0"]) * G
    # Gaussian part: F is linear in (s, tau), so the endpoints suffice
    gl, gh = _G["gl"], _G["gh"]
    gc = 0.5 * (gl + gh)
    gw = up(np.maximum(gc - gl, gh - gc))
    gabs = np.maximum(np.abs(gl), np.abs(gh))
    F = 0.0
    for s in (slo, shi):
        for tau in (-r, r):
            w = s * P.beta - sn * gc - n * tau / (n + 1)
            f = P.lam * w * (1 - (n + 1) * gc * gc) - gc
            mags = (P.lam_hi * (abs(s) * P.beta_hi + P.sn_hi * np.abs(gc) + n * abs(tau) / (n + 1))
                    * (1 + (n + 1) * gc * gc) + np.abs(gc))
            F = np.maximum(F, up(np.abs(f) + CE * mags))
    kg = 0.0
    for s in (slo, shi):
        for g in (gl, gh):
            v = np.abs(s * P.beta - sn * g) + CE * (abs(s) * P.beta_hi + P.sn_hi * np.abs(g))
            kg = np.maximum(kg, v)
    kg = up(kg + n * r / (n + 1)) * G
    dF = (P.lam_hi * P.sn_hi * (1 + (n + 1) * gabs * gabs) + 2 * P.lam_hi * (n + 1) * gabs * kg + 1.0) * G
    F = (F + gw * dF) * G
    J = _G["J"]
    Fw = maximum_filter1d(F, size=2 * J + 1, mode="nearest")[J:-J]
    kap = 0.0
    for s in (slo, shi):
        for z in (zl, zh):
            v = np.abs(s * P.beta - sn * z) + CE * (abs(s) * P.beta_hi + P.sn_hi * np.abs(z))
            kap = np.maximum(kap, v)
    kap = up(kap + n * r) * G
    zz = up(zabs + mub)
    B = n / 2.0 * (n * Fw + zz * kap * D / rl + (ebar * kap / rl + zz * n * Az) * (1 + D)) * G
    return B.astype(np.float64), gbar, ebar


# --------------------------------------------------------------------------
# analytic tails, in interval arithmetic
# --------------------------------------------------------------------------
def tails(P, L, Ly, I, estar):
    n = iv.mpf(P.n)
    R, SN = P.R, P.SN
    L, Ly = iv.mpf(L), iv.mpf(Ly)
    lam = SN / (n + 1)
    e = iv.exp(iv.mpf(1))
    pi = iv.pi
    eps = 1 / (40 * (n + 1))
    cr = iv.mpf(P.cr)
    Ca = 2 / ((2 * pi) * iv.sqrt(2 * pi)) * (1 + 1 / (n * (e * eps) ** 2)) * iv.exp(cr * cr / (4 * eps))
    a = 1 / (2 * (n + 1)) - 2 * eps
    c = (2 * n + 1) / (2 * (n + 1)) - eps
    b = -SN / (2 * (n + 1))
    require(a.a > 0 and (a * c - b * b).a > 0)
    HA2 = Ca * pi / iv.sqrt(a * c - b * b)
    dv = a - b * b / c
    require(dv.a > 0)
    tAV2 = Ca * iv.sqrt(pi / c) * iv.exp(-dv * L * L) / (dv * L)
    a2 = a - 2 * b * SN + c * n
    b2 = b - c * SN
    require(a2.a > 0)
    dy = c - b2 * b2 / a2
    require(dy.a > 0)
    tAY2 = Ca * iv.sqrt(pi / a2) * iv.exp(-dy * Ly * Ly) / (dy * Ly)
    mub = iv.mpf(P.mub)
    epy = 1 / (20 * (n + 1) ** 2)
    A = 1 / (2 * (n + 1) ** 2) - epy
    B = -lam / 2
    C0 = n + iv.mpf(1) / 2 - 2 * R * iv.mpf(P.b2)
    Cmin = iv.mpf('1.15') * B * B / A
    require(C0.a > Cmin.b, "radius too large for the Gaussian majorant of R'")
    q = (C0 - Cmin) / 4
    epz = iv.mpf(min(mp.mpf('0.25'), mp.mpf(q.a)))
    cc = 2 * (n + 1) * mub + 2 * R * iv.mpf(P.a1)
    cP = iv.mpf(cP_const(P, estar))
    CR = (iv.sqrt(2 * pi) * (n + 1) / (2 * pi) * iv.mpf(I) ** 2 * cP ** 2 * (2 + 2 / (e * epy))
          * 32 * (1 + 27 / (e * epz) ** 3) * iv.exp(cc * cc / (4 * epz)))
    C = C0 - 2 * epz
    require(A.a > 0 and C.a > 0 and (A * C - B * B).a > 0)
    HR2 = CR * pi / iv.sqrt(A * C - B * B)
    A3 = A - 2 * B * lam + C * lam * lam
    B3 = B - C * lam
    require(A3.a > 0)
    dw = C - B3 * B3 / A3
    require(dw.a > 0)
    tRW2 = CR * iv.sqrt(pi / A3) * iv.exp(-dw * L * L) / (dw * L)
    HA, HR = iv.sqrt(HA2), iv.sqrt(HR2)
    tail = iv.sqrt(tAV2) * HR + iv.sqrt(tAY2) * HR + HA * iv.sqrt(tRW2)
    return fhi(tail), dict(HA=fhi(HA), HR=fhi(HR), tAV=fhi(iv.sqrt(tAV2)), tAY=fhi(iv.sqrt(tAY2)),
                           tRW=fhi(iv.sqrt(tRW2)))


def choose_boxes(P, I, estar, target=2e-4):
    L = 8.0
    while True:
        Ly = P.sn * L + 6.0
        while True:
            t, info = tails(P, L, Ly, I, estar)
            if info["tAY"] * info["HR"] < target / 4 or Ly > P.sn * L + 60:
                break
            Ly += 2.0
        if t < target:
            return L, Ly
        L += 0.5
        if L > 80:
            raise RuntimeError("tail target not reached")


# --------------------------------------------------------------------------
# C_Q : matrix majorant and Schur test
# --------------------------------------------------------------------------
def _half_edges(fine_to, h, coarse_to, hc):
    nf = int(math.ceil(fine_to / h - 1e-9))
    e = [h * i for i in range(nf + 1)]
    x = e[-1]
    while x < coarse_to - 1e-9:
        x += hc
        e.append(x)
    return np.array(e)


def _sym(e):
    return np.concatenate([-e[::-1][:-1], e])


def C_Q(P, log=print):
    n = P.n
    sn, lam, mub = P.sn, P.lam, P.mub
    I, gstar, estar = crude_constants(P)
    L, Ly = choose_boxes(P, I, estar)
    hv = 0.0125 if n >= 4 else 0.01
    hy = min(2 * hv, 0.9 * hv / P.lam)
    hz = hv
    hzp = 2 * hz
    hc = 0.25
    Zm = hz * math.ceil(10.0 * P.vs / hz)
    L1 = math.sqrt(22.0 * (2 * n + 1))
    Y1 = P.sn * L1 + 6.0
    vp = _half_edges(L1, hv, L, hc)
    yp = _half_edges(Y1, hy, Ly, hc)
    L, Ly = float(vp[-1]), float(yp[-1])
    tail, tinfo = tails(P, L, Ly, I, estar)
    log(f"   boxes: L1={L1:.2f} Y1={Y1:.2f} L={L:.2f} Ly={Ly:.2f} hz={hz} Zm={Zm:.3f}; analytic tail <= {tail:.3e}")
    t0 = time.time()
    rows = [(float(dn(P.lam_lo * yp[i])), float(up(P.lam_hi * yp[i + 1]))) for i in range(len(yp) - 1)]
    with ProcessPoolExecutor(WORKERS, initializer=_init_table, initargs=(n, P.r_str, Zm, hz, hzp)) as pool:
        out = list(pool.map(_table_row, rows, chunksize=4))
    Btab = np.vstack([o[0] for o in out])
    log(f"   B table {Btab.shape} in {time.time() - t0:.0f}s")
    nz = Btab.shape[1]
    ze = _edges(Zm, hz)

    ve = _sym(vp)
    vl, vh = ve[:-1], ve[1:]
    vc = 0.5 * (vl + vh)
    vw = up(np.maximum(vc - vl, vh - vc))                        # half widths
    vwid = up(vh - vl)
    vabs = np.maximum(np.abs(vl), np.abs(vh))
    ye = _sym(yp)
    yl, yh = ye[:-1], ye[1:]
    yc = 0.5 * (yl + yh)
    yw = up(np.maximum(yc - yl, yh - yc))
    ywid = up(yh - yl)
    Kp = len(yp) - 1
    # ---- A^sharp ----
    uc = yc[None, :] - sn * vc[:, None]
    ue = CE * (np.abs(yc[None, :]) + P.sn_hi * np.abs(vc[:, None]))
    ua = up(np.abs(uc) + ue)                                     # >= |u| at centre
    vpl = np.maximum(dn(np.abs(vc) - P.cr), 0.0)[:, None]
    ulo = np.maximum(dn(np.abs(uc) - ue), 0.0)
    Elo = dn(dn(0.25 * dn(vpl * vpl)) + dn(0.5 * dn(ulo * ulo)))
    Elo = np.maximum(Elo, 0.0)
    dQv = up(np.abs(0.5 * vpl * np.sign(vc)[:, None] - sn * uc)
             + CE * (0.5 * vpl + P.sn_hi * (np.abs(yc[None, :]) + P.sn_hi * np.abs(vc[:, None]))))
    dQy = ua
    slope = (dQv * vw[:, None] + dQy * yw[None, :]) * G
    bal = yc * yc / (4.0 * (n + 1))                              # any column weight exp(bal) is valid
    expo = bal[None, :] - Elo + slope
    expo = up(expo + CE * (bal[None, :] + Elo + slope))
    uabs = (ua + yw[None, :] + P.sn_hi * vw[:, None]) * G        # sup |u| over the box
    w = 1 + P.beta * vc[:, None] * uc
    amp = np.abs(w) + CE * (1 + P.beta_hi * np.abs(vc[:, None]) * ua) \
        + P.beta_hi * np.abs(vc[:, None]) * ue
    amp = (amp + P.beta_hi * (vw[:, None] * (uabs + P.sn_hi * vabs[:, None]) + yw[None, :] * vabs[:, None])) * G
    k34 = fhi(1 / iv.sqrt((2 * iv.pi) * iv.sqrt(2 * iv.pi)))
    Ash = k34 * amp * exp_up(expo) * G
    Ash *= up(np.sqrt(vwid))[:, None] * ywid[None, :]
    Ash = Ash * G + _TINY
    del uc, ue, ua, ulo, Elo, dQv, dQy, slope, expo, uabs, w, amp
    # ---- R^sharp ----
    wc, ww, wwid = vc, vw, vwid
    wl, wh = vl, vh
    Rsh = np.empty((2 * Kp, len(wc)))
    lpref = fhi(iv.log((iv.mpf(n) + 1) / (2 * iv.pi)) / 2 + iv.log(2 * iv.pi) / 4)
    fine_w = wwid < 1.5 * hv
    fallback = 0
    for k in range(-Kp, Kp):
        ylo, yhi = float(ye[k + Kp]), float(ye[k + Kp + 1])
        lyl = float(dn(min(P.lam_lo * ylo, P.lam_hi * ylo)))
        lyh = float(up(max(P.lam_lo * yhi, P.lam_hi * yhi)))
        zlo = dn(wl - lyh)
        zhi = up(wh - lyl)
        if k >= 0:
            row, a_, b_ = k, zlo, zhi
        else:
            row, a_, b_ = -k - 1, -zhi, -zlo
        m = np.floor((a_ + Zm) / hz - 1e-9).astype(np.int64)
        logB = np.empty(len(wc))
        done = np.zeros(len(wc), dtype=bool)
        for mask in (fine_w, ~fine_w):
            if not mask.any():
                continue
            W = int(math.ceil(float((b_[mask] - a_[mask]).max()) / hz + 1e-9)) + 1
            if W <= nz:
                sw = sliding_window_view(Btab[row], W).max(axis=1)
                ok = mask & (m >= 0) & (m + W <= nz)
                idx = np.where(ok)[0]
                good = (ze[m[idx]] <= a_[idx]) & (b_[idx] <= ze[m[idx] + W])
                idx = idx[good]
                logB[idx] = log_up(sw[m[idx]])
                done[idx] = True
        if not done.all():
            nd = ~done
            fallback += int(nd.sum())
            yab = max(abs(ylo), abs(yhi))
            zab = np.maximum(np.abs(zlo[nd]), np.abs(zhi[nd]))
            logB[nd] = log_Bstar(P, yab, zab, I, estar)
        ycm = 0.5 * (ylo + yhi)
        yhw = float(up(max(ycm - ylo, yhi - ycm)))
        zc = wc - lam * ycm
        ze_ = CE * (np.abs(wc) + P.lam_hi * abs(ycm))
        zabs_hi = up(np.abs(zc) + ze_)
        zp_lo = np.maximum(dn(dn(np.abs(zc) - ze_) - mub), 0.0)
        zp_hi = np.maximum(up(zabs_hi - mub), 0.0)
        quad = up(0.25 * wc * wc)
        pen = dn(0.5 * (n + 1) * dn(zp_lo * zp_lo))
        # |dE/dw| = |-(n+1) zp sign(zc) + wc/2|
        dEw = up(np.abs(-(n + 1) * (np.maximum(np.abs(zc) - mub, 0.0) * np.sign(zc)) + 0.5 * wc)
                 + CE * ((n + 1) * zp_hi + 0.5 * np.abs(wc)) + (n + 1) * up(zp_hi - zp_lo))
        dEy = up(P.lam_hi * (n + 1) * zp_hi)
        slope = (dEw * ww + dEy * yhw + ww * ww / 4.0) * G
        b_k = bal[k + Kp]
        expo = lpref + logB + quad - pen - b_k + slope
        expo = up(expo + CE * (abs(lpref) + np.abs(logB) + quad + pen + b_k + slope))
        Rsh[k + Kp, :] = exp_up(expo)
    Rsh *= up(np.sqrt(wwid))[None, :]
    Rsh = Rsh * G + _TINY
    log(f"   cells using the global majorant: {fallback}")
    M = (Ash @ Rsh) * GS + 1e-290
    del Ash, Rsh
    require(np.isfinite(M).all())
    # ---- Schur test: valid for ANY positive p, q ----
    q = np.exp(-wc * wc / (8.0 * (2 * n + 1))) * np.sqrt(wwid)
    for _ in range(120):
        p = M @ q
        p /= p.max()
        q = M.T @ p
        q /= q.max()
    p = M @ q
    p /= p.max()
    p = np.maximum(p, 1e-250)
    q = np.maximum(q, 1e-250)
    amax = float(up(np.max(up(((M @ q) * GS + 1e-290) / p))))
    bmax = float(up(np.max(up(((M.T @ p) * GS + 1e-290) / q))))
    norm_in = float(up(np.sqrt(up(amax * bmax))))
    hs_in = float(np.sqrt((M * M).sum()))
    normK = up(norm_in + tail)
    cq = float(up(normK / dn(np.sqrt(dn(1 - P.cr)))))
    return cq, dict(L=L, Ly=Ly, L1=L1, Y1=Y1, hv=hv, hy=hy, hc=hc, norm_in=norm_in, hs_in=hs_in, tail=tail,
                    tails=tinfo, Btable_shape=list(Btab.shape), I_Gamma=I, eps_star=estar, fallback=fallback)


# --------------------------------------------------------------------------
def selftest():
    """Spot check of exp_up, log_up, asinh_err against 40-digit values."""
    rng = np.random.default_rng(12345)
    mp.mp.dps = 40
    worst = [0.0, 0.0, 0.0]
    xs = np.concatenate([rng.uniform(-690, 690, 1500), rng.uniform(-2, 2, 1500)])
    for x, v in zip(xs, exp_up(xs)):
        t = mp.exp(mp.mpf(float(x)))
        rel = (mp.mpf(float(v)) - t) / t
        require(0 <= rel < mp.mpf('5e-14'), (x, rel))
        worst[0] = max(worst[0], float(rel))
    xs = np.exp(rng.uniform(-200, 200, 3000))
    for x, v in zip(xs, log_up(xs)):
        d = mp.mpf(float(v)) - mp.log(mp.mpf(float(x)))
        require(d >= 0, x)
        worst[1] = max(worst[1], float(d / (1 + abs(v))))
    xs = np.concatenate([rng.uniform(-100, 100, 1500), rng.uniform(-1e-3, 1e-3, 1500)])
    v, e = asinh_err(xs)
    for x, a, b in zip(xs, v, e):
        d = abs(mp.mpf(float(a)) - mp.asinh(mp.mpf(float(x))))
        require(d <= b, (x, d, b))
        worst[2] = max(worst[2], float(d / mp.mpf(float(b))))
    a = rng.uniform(-8, 8, 300)
    b = a + rng.uniform(0, 0.05, 300)
    for lo, hi, m in zip(a, b, gauss_mass_up(a, b)):
        t = mp.ncdf(mp.mpf(float(hi))) - mp.ncdf(mp.mpf(float(lo)))
        require(mp.mpf(float(m)) >= t, (lo, hi))
    print(f"self-test passed: exp excess {worst[0]:.1e} (relative), log excess {worst[1]:.1e}, "
          f"asinh error/bound {worst[2]:.2f}, 300 Gaussian cells bounded")


def run_case(n, r_str, log=print):
    t0 = time.time()
    P = Par(n, r_str)
    ups = upsilon0(n)
    cs, csinfo = C_S(n)
    log(f"n={n} r={r_str}: Upsilon_0 <= {ups:.9f};  C_S <= {cs:.7f} (interior sup near x={csinfo['argmax']:.3f})")
    cq, qinfo = C_Q(P, log)
    chi = float(up(ups / P.sn_lo * (cs + cq) * P.r_hi * G))
    ok = chi < 1.0
    log(f"   ||M|| <= {qinfo['norm_in']:.7f} + {qinfo['tail']:.2e};  C_Q <= {cq:.7f}")
    log(f"   chi_{n}({r_str}) <= {chi:.7f}  ->  {'PASS' if ok else 'FAIL'}   [{time.time() - t0:.0f}s]")
    return dict(n=n, r=r_str, upsilon0=ups, C_S=cs, C_S_info=csinfo, norm_M=qinfo['norm_in'], C_Q=cq,
                C_Q_info=qinfo, chi=chi, certified=bool(ok), seconds=time.time() - t0)


DEFAULT_CASES = ["1:0.10", "2:0.045", "3:0.025", "4:0.016", "5:0.011", "6:0.008", "8:0.0044", "10:0.0026"]

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", nargs="*", default=None, help="n:r pairs, e.g. 2:0.045")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    selftest()
    res = []
    for cs_ in (a.cases or DEFAULT_CASES):
        res.append(run_case(int(cs_.split(":")[0]), cs_.split(":")[1]))
        sys.stdout.flush()
    out = a.out or os.path.join(os.path.dirname(os.path.abspath(__file__)), "mr_radii_outward.json")
    with open(out, "w") as f:
        json.dump(dict(results=res), f, indent=1)
    print("\nsummary (upper bounds)")
    for x in res:
        print(f"  n={x['n']:2d} r={x['r']:<7s} Upsilon0={x['upsilon0']:.7f} C_S={x['C_S']:.6f} "
              f"||M||={x['norm_M']:.6f} C_Q={x['C_Q']:.6f} chi={x['chi']:.6f}  {'PASS' if x['certified'] else 'FAIL'}")
    sys.exit(0 if all(x["certified"] for x in res) else 1)
