#!/usr/bin/env python3
"""
mr_radii_float.py

Floating-point evaluation (with explicit outward inflation) of the constants of
Theorems mr:thm:criterion and mr:thm:radii (macroscopic uniqueness radius,
symmetric one-shot n-insider Gaussian auction).  For each pair (n, r) it bounds
Upsilon_0(n), C_S(n), C_Q(n, r) and checks
    chi_n(r) = Upsilon_0 / sqrt(n) * (C_S + C_Q) * r < 1.

Every integral over a bounded region is a sum over cells of measure times
supremum; unbounded regions have analytic majorants.  Rounding is covered by
the inflation factor INFL and the slack SLACK.  This is NOT interval
arithmetic; see mr_radii_outward.py for the outward-rounded version.

Usage:  python3 mr_radii_float.py                 (the eight printed pairs)
        python3 mr_radii_float.py --cases 1:0.10 2:0.045
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import argparse
import json
import math
import os
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.special import erfc, ndtr
from scipy.ndimage import maximum_filter1d
import mpmath as mp

INFL = 1.0 + 1e-9      # relative inflation applied to every certified table
SLACK = 1e-11          # absolute slack on suprema / infima of linear forms
WORKERS = 3


# --------------------------------------------------------------------------
# constants
# --------------------------------------------------------------------------
class Par:
    def __init__(self, n, r):
        self.n = n
        self.r = r
        self.sn = math.sqrt(n)
        self.beta = 1.0 / self.sn
        self.lam = self.sn / (n + 1)
        self.vs = 1.0 / math.sqrt(n + 1)          # varsigma
        self.mub = self.lam * n * r * INFL          # bar mu = lambda n r
        self.cr = r * self.sn * INFL                # r sqrt(n)
        self.a1 = self.sn + n * n * r               # Gamma(x) = r (a1 |x| + b2 x^2)
        self.b2 = self.sn + 2 * n * self.sn + n * n * r
        assert r * self.sn < 0.5 and 2 * r * self.b2 < (n + 1) / 2.0 - 0.05, "radius too large for the majorants"


def upsilon0(n):
    """Closed-form bound of Theorem C (monograph, bound on the inverse), evaluated in interval arithmetic."""
    iv = mp.iv
    iv.dps = 30
    N = iv.mpf(n)
    al = N / (N + 1)
    mu2 = al * (N * N - 4) / (N + 1) ** 2
    tau2 = al * abs(N - 2) * iv.sqrt(2) / (N + 1) ** 2
    th = max(mp.mpf(3) / 8, mp.mpf(n - 2) / (n + 2))
    th = iv.mpf(th)
    mu2p = mu2 if n > 2 else iv.mpf(0)
    Up = 1 / ((1 - mu2p) * (1 - th))
    a = (N + 1) * tau2 * Up
    S = (N + 1) ** 2 + a * a + Up * Up
    even = iv.sqrt((S + iv.sqrt(S * S - 4 * (N + 1) ** 2 * Up * Up)) / 2)
    odd = (N + 1) / (2 * (1 - th))
    return float(max(mp.mpf(even.b), mp.mpf(odd.b))) * INFL


# --------------------------------------------------------------------------
# C_S : shift constant
# --------------------------------------------------------------------------
def shift_coeffs(n):
    c = n * math.sqrt(n) / (n + 1)
    tau2 = (2 * n + 1) / (n + 1) ** 2
    a1 = n * n / (n + 1) ** 2
    a2 = c
    a3 = n * n * math.sqrt(n) / (n + 1) ** 3
    b1 = (n + 1) / n * (a1 - a2 * c)
    q0 = (n + 1) / n * a1 * c + (2 * a1 * c - a2 * c * c) / n      # coefficient of x
    q1 = -(n + 1) / n * a3 * c / tau2                               # coefficient of xi
    q2 = a1 * c * c / (n * tau2)                                    # coefficient of x^2 xi
    q3 = -a3 * c * c / (n * tau2 * tau2)                            # coefficient of x (xi^2 - tau^2)
    return c, tau2, b1, q0, q1, q2, q3


def C_S(n, quick=False):
    """sup_x sigma_n(x),  sigma_n(x) = |b1| E[1/<cx+xi>] + E[|p(x,xi)|/<cx+xi>^2],  xi ~ N(0,tau^2)."""
    c, tau2, b1, q0, q1, q2, q3 = shift_coeffs(n)
    tau = math.sqrt(tau2)
    X0 = 300.0
    Xi = 9.5 * tau
    nxi = 1200 if quick else 2400
    xe = np.linspace(-Xi, Xi, nxi + 1)
    xl, xh = xe[:-1], xe[1:]
    xc = 0.5 * (xl + xh)
    hxi = xh - xl
    mass = (ndtr(xh / tau) - ndtr(xl / tau))
    mass = np.where(xl >= 0, ndtr(-xl / tau) - ndtr(-xh / tau), mass) * INFL + 1e-300
    xiabs = np.maximum(np.abs(xl), np.abs(xh))
    h1 = 0.008 if quick else 0.004
    h2 = 0.1 if quick else 0.05
    edges = np.concatenate([np.arange(0, 12, h1), np.arange(12, X0 + h2 / 2, h2)])
    best = 0.0
    arg = 0.0
    for i0 in range(0, len(edges) - 1, 400):
        el = edges[i0:i0 + 400][:len(edges) - 1 - i0][:, None]
        eh = edges[i0 + 1:i0 + 401][:, None]
        el = el[:eh.shape[0]]
        xm = 0.5 * (el + eh)
        hx = eh - el
        # p at the centre and mean-value correction
        pc = q0 * xm + q1 * xc[None, :] + q2 * xm * xm * xc[None, :] + q3 * xm * (xc[None, :] ** 2 - tau2)
        Dx = abs(q0) + 2 * abs(q2) * eh * xiabs[None, :] + abs(q3) * (xiabs[None, :] ** 2 + tau2)
        Dxi = abs(q1) + abs(q2) * eh * eh + 2 * abs(q3) * eh * xiabs[None, :]
        pabs = np.abs(pc) + 0.5 * (hx * Dx + hxi[None, :] * Dxi) + SLACK
        tlo = c * el + xl[None, :] - SLACK
        thi = c * eh + xh[None, :] + SLACK
        tmin = np.where((tlo <= 0) & (thi >= 0), 0.0, np.minimum(np.abs(tlo), np.abs(thi)))
        jw2 = 1.0 + tmin * tmin
        val = (mass[None, :] * (abs(b1) / np.sqrt(jw2) + pabs / jw2)).sum(axis=1) * INFL
        k = int(np.argmax(val))
        if val[k] > best:
            best, arg = float(val[k]), float(xm[k, 0])
    # tail in xi (|xi| > Xi), uniformly for |x| <= X0
    ptail = float(erfc(Xi / (tau * math.sqrt(2)))) * INFL
    al_ = (abs(q0) + abs(q3) * tau2) * X0
    be_ = abs(q1) + abs(q2) * X0 * X0
    ga_ = abs(q3) * X0
    xi_tail = abs(b1) * ptail + math.sqrt(3 * (al_ ** 2 + be_ ** 2 * tau2 + 3 * ga_ ** 2 * tau2 ** 2)) * math.sqrt(ptail)
    interior = (best + xi_tail) * INFL
    # tail in x (|x| >= X0), eps = 1/8
    eps = 0.125
    m0 = c * X0
    Eabs = tau * math.sqrt(2 / math.pi)
    t1 = abs(b1) * (1 / ((1 - eps) * m0) + math.exp(-(eps * m0) ** 2 / (2 * tau2)))
    t2 = (abs(q2) * Eabs + (abs(q0) + abs(q3) * math.sqrt(2) * tau2) / X0 + abs(q1) * Eabs / X0 ** 2) / ((1 - eps) * c) ** 2
    kk = (eps * c) ** 2 / (4 * tau2)
    assert kk * X0 * X0 > 2.0, "x-tail bound must be decreasing beyond X0"
    t3 = 2 * math.sqrt(X0 ** 2 * q0 ** 2 + q1 ** 2 * tau2 + X0 ** 4 * q2 ** 2 * tau2 + 2 * X0 ** 2 * q3 ** 2 * tau2 ** 2) * math.exp(-kk * X0 * X0)
    xtail = (t1 + t2 + t3) * INFL
    return max(interior, xtail), dict(interior=interior, argmax=arg, xtail=xtail, xi_tail=xi_tail)


# --------------------------------------------------------------------------
# flat-top Gaussian gamma^sharp(z) = gamma((|z| - mub)_+), gamma = N(0, vs^2)
# --------------------------------------------------------------------------
def gsharp_mass(P, lo, hi):
    """Upper bound for the integral of gamma^sharp over cells [lo, hi] not straddling 0."""
    a = np.minimum(np.abs(lo), np.abs(hi))
    b = np.maximum(np.abs(lo), np.abs(hi))
    g0 = 1.0 / (math.sqrt(2 * math.pi) * P.vs)
    flat = g0 * np.clip(np.minimum(b, P.mub) - np.minimum(a, P.mub), 0, None)
    ta = np.maximum(a - P.mub, 0.0) / P.vs
    tb = np.maximum(b - P.mub, 0.0) / P.vs
    return (flat + (ndtr(-ta) - ndtr(-tb))) * INFL + 1e-300


def gamma_tail(P, Z, extra=0.0):
    """Upper bound for  2 * int_Z^infty e^{extra (x - mub)} e^{Gamma(x)} gamma^sharp(x) dx,
    Gamma(x) = r (a1 x + b2 x^2)."""
    T0 = Z - P.mub
    al = 1.0 / (2 * P.vs ** 2) - P.r * P.b2
    be = P.r * P.a1 + 2 * P.r * P.b2 * P.mub + extra
    c0 = P.r * P.a1 * P.mub + P.r * P.b2 * P.mub ** 2
    assert 2 * al * T0 > be + 1
    return 2.0 / (math.sqrt(2 * math.pi) * P.vs) * math.exp(c0 - al * T0 * T0 + be * T0) / (2 * al * T0 - be) * INFL


def crude_constants(P):
    """I_Gamma, bar g_*, bar eps_* of Lemma 6 (global majorants)."""
    al = 1.0 / (2 * P.vs ** 2) - P.r * P.b2
    be = P.mub / P.vs ** 2 + P.r * P.a1
    pref = 2.0 / (math.sqrt(2 * math.pi) * P.vs) * math.sqrt(math.pi / al)
    I = pref * math.exp(be * be / (4 * al)) * INFL
    gstar = I
    estar = math.exp(gstar) * (1 + P.mub) * pref * math.exp((be + 1) ** 2 / (4 * al)) * INFL
    return I, gstar, estar


def cP_const(P, estar):
    n, r = P.n, P.r
    return n / 2.0 * (n * (P.lam * P.sn * (n + 1) * (1 + P.mub) ** 2 + (1 + P.mub)) + (1 + P.mub) * P.sn / r
                      + estar * P.sn / r + n * (1 + P.mub)) * INFL


def log_Bstar(P, yabs, zabs, I, estar):
    """Logarithm of the global majorant B_*(y, z) >= B(lam y, z), valid for all (y, z)."""
    n, r = P.n, P.r
    kap = yabs / (n + 1) + P.sn * zabs + n * r
    zz = zabs + P.mub
    G = r * (P.a1 * zabs + P.b2 * zabs * zabs)
    br = n * (P.lam * kap * (1 + (n + 1) * zz * zz) + zz) + zz * kap / r + estar * kap / r + n * zz * zabs
    return G + np.log(n / 2.0 * I * br * INFL)


# --------------------------------------------------------------------------
# B-table: B^sharp[k, m] >= sup of B(s, z) over s-cell k (s >= 0) and z-cell m
# --------------------------------------------------------------------------
_G = {}


def _init_table(n, r, Zm, hz, hzp):
    P = Par(n, r)
    nz = int(round(2 * Zm / hz))
    nzp = int(round(2 * Zm / hzp))
    ze = -Zm + hz * np.arange(nz + 1)
    pe = -Zm + hzp * np.arange(nzp + 1)
    ze[nz // 2] = 0.0
    pe[nzp // 2] = 0.0
    _G.update(P=P, Zm=Zm, hz=hz, zl=ze[:-1].copy(), zh=ze[1:].copy(), pl=pe[:-1].copy(), ph=pe[1:].copy())
    _G["mass"] = gsharp_mass(P, _G["pl"], _G["ph"])
    _G["T0"] = gamma_tail(P, Zm, 0.0)
    _G["T1"] = (1 + 2 * P.mub) * gamma_tail(P, Zm, 1.0)
    J = int(math.ceil(P.mub / hz)) + 1
    _G["J"] = J
    ge = -Zm - J * hz + hz * np.arange(nz + 2 * J + 1)
    _G["gl"], _G["gh"] = ge[:-1].copy(), ge[1:].copy()


def _A_sup(slo, shi, zstar):
    """sup over s in [slo, shi] of |asinh(s + z) - asinh(s)| at fixed z = zstar."""
    s0 = np.clip(-0.5 * zstar, slo, shi)
    return np.abs(np.arcsinh(s0 + zstar) - np.arcsinh(s0)) * (1 + 4e-15) + 1e-15


def _A2_sup(slo, shi, a, b):
    s0 = np.clip(-0.5 * (a + b), slo, shi)
    return np.abs(np.arcsinh(s0 + a) - np.arcsinh(s0 + b)) * (1 + 4e-15) + 1e-15


def _table_row(args):
    slo, shi = args
    P = _G["P"]
    n, r, sn = P.n, P.r, P.sn
    zl, zh, pl, ph = _G["zl"], _G["zh"], _G["pl"], _G["ph"]
    zabs = np.maximum(np.abs(zl), np.abs(zh))
    pabs = np.maximum(np.abs(pl), np.abs(ph))
    zstar = np.where(np.abs(zl) > np.abs(zh), zl, zh)
    pstar = np.where(np.abs(pl) > np.abs(ph), pl, ph)
    Az = _A_sup(slo, shi, zstar)                               # (nz,)
    Ap = _A_sup(slo, shi, pstar)                               # (nzp,)

    def labs(lo, hi):
        c = [np.abs(sn * s - n * sn * z) for s in (slo, shi) for z in (lo, hi)]
        return np.maximum(np.maximum(c[0], c[1]), np.maximum(c[2], c[3])) + SLACK
    lz = labs(zl, zh)
    lp = labs(pl, ph)
    # one-dimensional quantities bar g(s), bar eps(s)
    Gp = r * Ap * (lp + n * n * r) + 0.5 * n * n * r * r * Ap * Ap
    gbar = (float((_G["mass"] * Gp).sum()) + _G["T0"]) * INFL
    ebar = math.exp(gbar) * (float((_G["mass"] * (pabs + P.mub) * np.expm1(Gp)).sum()) + _G["T1"]) * INFL
    # D(s, z)
    A2 = np.maximum(_A2_sup(slo, shi, zh[:, None], pl[None, :]), _A2_sup(slo, shi, zl[:, None], ph[None, :]))
    dz = n * sn * np.maximum(np.abs(zh[:, None] - pl[None, :]), np.abs(ph[None, :] - zl[:, None])) + SLACK
    br1 = (lz[:, None] + n * n * r) * A2 + dz * Ap[None, :]
    br2 = (lp[None, :] + n * n * r) * A2 + dz * Az[:, None]
    dG = r * (np.minimum(br1, br2) + 0.5 * n * n * r * A2 * (Az[:, None] + Ap[None, :]))
    D = np.expm1(dG) @ _G["mass"]
    D = (D + np.exp(r * (P.a1 * zabs + P.b2 * zabs * zabs)) * _G["T0"]) * INFL
    # Gaussian part: sup over |tau| <= r of |F(s, z', tau)|, z' = z + lam n tau
    gl, gh = _G["gl"], _G["gh"]
    gc = 0.5 * (gl + gh)
    gabs = np.maximum(np.abs(gl), np.abs(gh))
    hz = _G["hz"]
    F = 0.0
    for s in (slo, shi):
        for tau in (-r, r):
            F = np.maximum(F, np.abs(P.lam * (s / sn - sn * gc - n * tau / (n + 1)) * (1 - (n + 1) * gc * gc) - gc))
    kg = np.maximum(np.abs(slo / sn - sn * gl), np.maximum(np.abs(slo / sn - sn * gh),
                    np.maximum(np.abs(shi / sn - sn * gl), np.abs(shi / sn - sn * gh)))) + n * r / (n + 1)
    dF = P.lam * sn * (1 + (n + 1) * gabs * gabs) + 2 * P.lam * (n + 1) * gabs * kg + 1.0
    F = F + 0.5 * hz * dF * (1 + 1e-9) + SLACK
    J = _G["J"]
    Fw = maximum_filter1d(F, size=2 * J + 1, mode="nearest")[J:-J]
    kap = np.maximum(np.abs(slo / sn - sn * zl), np.maximum(np.abs(slo / sn - sn * zh),
                     np.maximum(np.abs(shi / sn - sn * zl), np.abs(shi / sn - sn * zh)))) + SLACK + n * r
    zz = zabs + P.mub
    B = n / 2.0 * (n * Fw + zz * kap * D / r + (ebar * kap / r + zz * n * Az) * (1 + D)) * INFL
    return B.astype(np.float64), gbar, ebar


# --------------------------------------------------------------------------
# analytic tails (Lemma 7 of the text), evaluated in 40-digit arithmetic
# --------------------------------------------------------------------------
def tails(P, L, Ly, I, estar):
    mp.mp.dps = 40
    n = mp.mpf(P.n)
    r = mp.mpf(P.r)
    sn = mp.sqrt(n)
    lam = sn / (n + 1)
    e = mp.e
    # ---- A' = A omega^{-1/2} ----
    eps = mp.mpf(1) / (40 * (n + 1))
    cr = mp.mpf(P.cr)
    Ca = (2 * mp.pi) ** (-1.5) * 2 * (1 + 1 / (n * (e * eps) ** 2)) * mp.exp(cr * cr / (4 * eps))
    a = 1 / (2 * (n + 1)) - 2 * eps
    c = (2 * n + 1) / (2 * (n + 1)) - eps
    b = -sn / (2 * (n + 1))
    assert a > 0 and a * c - b * b > 0
    HA2 = Ca * mp.pi / mp.sqrt(a * c - b * b)
    dv = a - b * b / c
    tAV2 = Ca * mp.sqrt(mp.pi / c) * mp.exp(-dv * L * L) / (dv * L)
    a2 = a - 2 * b * sn + c * n
    b2 = b - c * sn
    dy = c - b2 * b2 / a2
    assert dv > 0 and dy > 0 and a2 > 0
    tAY2 = Ca * mp.sqrt(mp.pi / a2) * mp.exp(-dy * Ly * Ly) / (dy * Ly)
    # ---- R' = omega^{1/2} R ----
    mub = mp.mpf(P.mub)
    epy = 1 / (20 * (n + 1) ** 2)
    A = 1 / (2 * (n + 1) ** 2) - epy
    B = -lam / 2
    C0 = n + mp.mpf(1) / 2 - 2 * r * mp.mpf(P.b2)
    Cmin = mp.mpf('1.15') * B * B / A
    assert C0 > Cmin, "radius too large for the Gaussian majorant of R'"
    epz = min(mp.mpf(1) / 4, (C0 - Cmin) / 4)
    cc = 2 * (n + 1) * mub + 2 * r * mp.mpf(P.a1)
    cP = mp.mpf(cP_const(P, estar))
    CR = (mp.sqrt(2 * mp.pi) * (n + 1) / (2 * mp.pi) * mp.mpf(I) ** 2 * cP ** 2 * (2 + 2 / (e * epy))
          * 32 * (1 + 27 / (e * epz) ** 3) * mp.exp(cc * cc / (4 * epz)))
    C = C0 - 2 * epz
    assert A > 0 and C > 0 and A * C - B * B > 0
    HR2 = CR * mp.pi / mp.sqrt(A * C - B * B)
    A3 = A - 2 * B * lam + C * lam * lam
    B3 = B - C * lam
    dw = C - B3 * B3 / A3
    assert dw > 0 and A3 > 0
    tRW2 = CR * mp.sqrt(mp.pi / A3) * mp.exp(-dw * L * L) / (dw * L)
    HA, HR = mp.sqrt(HA2), mp.sqrt(HR2)
    tail = mp.sqrt(tAV2) * HR + mp.sqrt(tAY2) * HR + HA * mp.sqrt(tRW2)
    return float(tail) * INFL, dict(HA=float(HA), HR=float(HR), tAV=float(mp.sqrt(tAV2)), tAY=float(mp.sqrt(tAY2)),
                                    tRW=float(mp.sqrt(tRW2)), dv=float(dv), dy=float(dy), dw=float(dw))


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
            return L, Ly, t, info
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


def C_Q(P, quick=False, log=print):
    n, r = P.n, P.r
    I, gstar, estar = crude_constants(P)
    L, Ly, tail, tinfo = choose_boxes(P, I, estar)
    hv = 0.02 if quick else 0.01
    if n >= 4 and not quick:
        hv = 0.0125
    hy = min(2 * hv, 0.9 * hv / P.lam)
    hz = hv
    hzp = 2 * hz
    hc = 0.25                                     # coarse cells beyond the fine boxes
    Zm = hz * math.ceil(10.0 * P.vs / hz)
    L1 = math.sqrt(22.0 * (2 * n + 1))
    Y1 = P.sn * L1 + 6.0
    vp = _half_edges(L1, hv, L, hc)
    yp = _half_edges(Y1, hy, Ly, hc)
    L, Ly = float(vp[-1]), float(yp[-1])
    tail, tinfo = tails(P, L, Ly, I, estar)
    log(f"   boxes: fine |v|,|w| <= {L1:.2f} (h={hv}), |y| <= {Y1:.2f} (h={hy:.5f}); coarse (h={hc}) to L={L:.2f}, Ly={Ly:.2f}; hz={hz}, Zm={Zm:.3f}; analytic tail <= {tail:.3e}")
    # ---- B table: one row per y-cell with y >= 0 ----
    t0 = time.time()
    rows = [(float(P.lam * yp[i] * (1 - 1e-13)), float(P.lam * yp[i + 1] * (1 + 1e-13))) for i in range(len(yp) - 1)]
    with Pool(WORKERS, initializer=_init_table, initargs=(n, r, Zm, hz, hzp)) as pool:
        out = pool.map(_table_row, rows, chunksize=4)
    Btab = np.vstack([o[0] for o in out])
    log(f"   B table {Btab.shape} in {time.time() - t0:.0f}s; max bar g = {max(o[1] for o in out):.4f}, max bar eps = {max(o[2] for o in out):.4f}")
    nz = Btab.shape[1]
    # ---- cells ----
    ve = _sym(vp)
    vl, vh = ve[:-1], ve[1:]
    vc = 0.5 * (vl + vh)
    hvv = vh - vl
    vabs = np.maximum(np.abs(vl), np.abs(vh))
    ye = _sym(yp)
    yl, yh = ye[:-1], ye[1:]
    yc = 0.5 * (yl + yh)
    hyy = yh - yl
    Kp = len(yp) - 1
    # ---- A^sharp[i, k] >= sup of sqrt(phi_r(v)) |1 + beta v u| phi(u), u = y - sqrt(n) v ----
    uc = yc[None, :] - P.sn * vc[:, None]
    vpl = np.maximum(np.abs(vc) - P.cr, 0.0)
    Q = 0.25 * vpl[:, None] ** 2 + 0.5 * uc * uc
    dQv = np.abs(0.5 * vpl[:, None] * np.sign(vc)[:, None] - P.sn * uc)
    dQy = np.abs(uc)
    uabs = np.abs(uc) + 0.5 * (hyy[None, :] + P.sn * hvv[:, None]) + SLACK
    amp = np.abs(1 + P.beta * vc[:, None] * uc) + P.beta * 0.5 * (hvv[:, None] * (uabs + P.sn * vabs[:, None]) + hyy[None, :] * vabs[:, None]) + SLACK
    # balancing weights c_k = exp(y_k^2 / (4 (n + 1))): column k of A^sharp is multiplied by c_k and row k of
    # R^sharp divided by c_k; the product is unchanged and no entry overflows
    bal = yc * yc / (4.0 * (n + 1))
    Ash = (2 * math.pi) ** (-0.75) * amp * np.exp(-Q + bal[None, :] + 0.5 * (dQv * hvv[:, None] + dQy * hyy[None, :]) + 1e-12) * INFL
    Ash *= np.sqrt(hvv)[:, None] * hyy[None, :]
    del Q, dQv, dQy, uabs, amp, uc
    # ---- R^sharp[k, j] >= sup of gamma^sharp(z) B(lam y, z) / sqrt(phi(w)), z = w - lam y ----
    wl, wh, wc, hww = vl, vh, vc, hvv
    Rsh = np.empty((2 * Kp, len(wc)))
    lpref = 0.5 * math.log((n + 1) / (2 * math.pi)) + 0.25 * math.log(2 * math.pi)
    fine_w = hww < 1.5 * hv
    from numpy.lib.stride_tricks import sliding_window_view
    for k in range(-Kp, Kp):
        ylo, yhi = float(ye[k + Kp]), float(ye[k + Kp + 1])
        hyk = yhi - ylo
        zlo = wl - P.lam * yhi - SLACK
        zhi = wh - P.lam * ylo + SLACK
        if k >= 0:
            row = k
            a_, b_ = zlo, zhi
        else:
            row = -k - 1
            a_, b_ = -zhi, -zlo
        m = np.floor((a_ + Zm) / hz - 1e-9).astype(np.int64)
        logB = np.empty(len(wc))
        done = np.zeros(len(wc), dtype=bool)
        for mask in (fine_w, ~fine_w):
            if not mask.any():
                continue
            W = int(math.ceil(float((b_[mask] - a_[mask]).max()) / hz + 1e-9)) + 1
            if W <= nz:
                sw = sliding_window_view(Btab[row], W).max(axis=1)         # sw[m] = max B[m .. m+W-1]
                ok = mask & (m >= 0) & (m + W <= nz)
                ok &= (b_ <= -Zm + (m + W) * hz)
                logB[ok] = np.log(sw[m[ok]])
                done |= ok
        if not done.all():
            nd = ~done
            yab = max(abs(ylo), abs(yhi))
            zab = np.maximum(np.abs(zlo[nd]), np.abs(zhi[nd]))
            logB[nd] = log_Bstar(P, yab, zab, I, estar)
        zc = wc - P.lam * (ylo + 0.5 * hyk)
        zp = np.maximum(np.abs(zc) - P.mub, 0.0) * np.sign(zc)
        E = -(n + 1) * 0.5 * zp * zp + 0.25 * wc * wc
        dEw = np.abs(-(n + 1) * zp + 0.5 * wc)
        dEy = np.abs(P.lam * (n + 1) * zp)
        Rsh[k + Kp, :] = np.exp(lpref + logB + E - bal[k + Kp] + 0.5 * (dEw * hww + dEy * hyk) + hww * hww / 16 + 1e-12) * INFL
    Rsh *= np.sqrt(hww)[None, :]
    M = (Ash @ Rsh) * INFL                         # (kernel majorant on cell (i, j)) * sqrt(|V_i| |W_j|)
    del Ash, Rsh
    assert np.isfinite(M).all()
    # ---- Schur test with approximate singular vectors ----
    q = np.exp(-wc * wc / (8.0 * (2 * n + 1))) * np.sqrt(hww)
    for _ in range(120):
        p = M @ q
        p /= p.max()
        q = M.T @ p
        q /= q.max()
    p = M @ q
    p /= p.max()
    p = np.maximum(p, 1e-250)
    q = np.maximum(q, 1e-250)
    amax = float(np.max((M @ q) / p))
    bmax = float(np.max((M.T @ p) / q))
    norm_in = math.sqrt(amax * bmax) * INFL
    hs_in = float(np.sqrt((M * M).sum()))
    normK = norm_in + tail
    cq = normK / math.sqrt(1 - P.cr) * INFL
    return cq, dict(L=L, Ly=Ly, L1=L1, Y1=Y1, hv=hv, hy=hy, hc=hc, norm_in=norm_in, hs_in=hs_in, tail=tail, tails=tinfo,
                    Btable_shape=list(Btab.shape), I_Gamma=I, eps_star=estar)


# --------------------------------------------------------------------------
def run_case(n, r, quick, log=print):
    t0 = time.time()
    P = Par(n, r)
    assert r < P.beta
    ups = upsilon0(n)
    cs, csinfo = C_S(n, quick)
    log(f"n={n} r={r}: Upsilon_0 <= {ups:.6f};  C_S <= {cs:.5f} (interior sup near x={csinfo['argmax']:.3f}, x-tail bound {csinfo['xtail']:.4f})")
    cq, qinfo = C_Q(P, quick, log)
    kappa = ups / P.sn * (cs + cq) * r * INFL
    ok = kappa < 1.0
    log(f"   ||K|| <= {qinfo['norm_in']:.5f} + {qinfo['tail']:.1e} (Hilbert-Schmidt bound of the same matrix: {qinfo['hs_in']:.4f});  C_Q <= {cq:.5f}")
    log(f"   kappa(n={n}, r={r}) <= {kappa:.5f}   ->  {'CERTIFIED: uniqueness in the W-ball of radius ' + str(r) if ok else 'NOT certified'}   [{time.time() - t0:.0f}s]")
    return dict(n=n, r=r, upsilon0=ups, C_S=cs, C_S_info=csinfo, C_Q=cq, C_Q_info=qinfo, kappa=kappa, certified=bool(ok),
                relative_radius=r * P.sn, seconds=time.time() - t0)


DEFAULT_CASES = [(1, 0.10), (2, 0.045), (3, 0.025), (4, 0.016), (5, 0.011), (6, 0.008), (8, 0.0044), (10, 0.0026)]

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--cases", nargs="*", default=None, help="n:r pairs, e.g. 2:0.05")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    cases = DEFAULT_CASES if not a.cases else [(int(c.split(":")[0]), float(c.split(":")[1])) for c in a.cases]
    res = []
    for n, r in cases:
        res.append(run_case(n, r, a.quick))
        sys.stdout.flush()
    out = a.out or os.path.join(os.path.dirname(os.path.abspath(__file__)), "mr_radii_float.json")
    with open(out, "w") as f:
        json.dump(dict(quick=a.quick, infl=INFL, slack=SLACK, results=res), f, indent=1)
    print("\nsummary")
    for x in res:
        print(f"  n={x['n']}: r={x['r']}  r*sqrt(n)={x['relative_radius']:.4f}  Upsilon0={x['upsilon0']:.4f}  C_S={x['C_S']:.4f}  C_Q={x['C_Q']:.4f}  kappa={x['kappa']:.4f}  {'PASS' if x['certified'] else 'FAIL'}")
    sys.exit(0 if all(x["certified"] for x in res) else 1)
