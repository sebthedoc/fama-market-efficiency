#!/usr/bin/env python3
"""Numerical verification for clockless_bursts.tex.

Benchmark: sigma_z = Sigma = 1, a = 1/4, k = 1/10 (V0 = 2, kappa = sqrt(2k)).

S1  constants ell_G, v_h.
S2  clockless burst cycle (regimes switched by exit times of the order flow):
    renewal-reward bounds on (V, Pi) for a list of F.
S2b closed-loop Monte Carlo of an order-flow-triggered regime rule: the
    posterior stays conditionally Gaussian (calibration of e^2/gamma).
S3  ray inequality along order-flow-adapted gain paths (pathwise).
S4  decoy profile, exact discrete-time Bayesian model: calibration of the
    price, the variance formula and the revenue formula.
S5  decoy profile in the exact-tracking limit: scaling of Pi and V in q.

All numbers are floating point Monte Carlo or quadrature; none is an
interval certificate. At most 4 worker processes are used.
"""
import math
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy import integrate, optimize

SZ, SIG, A, K = 1.0, 1.0, 0.25, 0.10
V0 = SIG / (2 * A)
KAP = math.sqrt(2 * K)
WORKERS = 4
OK = []


def check(name, cond, detail=""):
    OK.append(bool(cond))
    print(f"   [{'PASS' if cond else 'FAIL'}] {name} {detail}")


# ---------------------------------------------------------------- S1
def phiG(v):
    return SZ * math.sqrt(SIG - 2 * A * v) * (1 - KAP * math.sqrt(2 / (math.pi * v)))


def constants():
    r = optimize.minimize_scalar(lambda v: -phiG(v) / v,
                                 bounds=(4 * K / math.pi + 1e-9, V0 - 1e-9),
                                 method="bounded", options={"xatol": 1e-13})
    return -r.fun, r.x


# ---------------------------------------------------------------- S2
def descent(vhi, vlo, b):
    """Exact integrals over a descent gamma' = Sigma - 2a gamma - b gamma^2."""
    beta = SZ * math.sqrt(b)

    def den(g):
        return b * g * g + 2 * A * g - SIG

    def q(fun):
        f = lambda u: fun(math.exp(u)) * math.exp(u) / den(math.exp(u))
        return integrate.quad(f, math.log(vlo), math.log(vhi), epsabs=0, epsrel=1e-11, limit=400)[0]

    t = q(lambda g: 1.0)
    vint = q(lambda g: g)
    rev = q(lambda g: beta * g)
    cost = q(lambda g: KAP * beta * math.sqrt(2 * g / math.pi))
    return t, vint, rev, cost


def rise(vlo, vhi):
    f = lambda g: 1.0 / (SIG - 2 * A * g)
    t = integrate.quad(f, vlo, vhi, epsrel=1e-12)[0]
    vint = integrate.quad(lambda g: g * f(g), vlo, vhi, epsrel=1e-12)[0]
    return t, vint


def clockless_cycle(F, ellG, vh, h0_exp=8):
    Phi = phiG(vh)
    TH = 1.0 / F
    eps2 = F * F / 10
    h0 = F ** h0_exp
    b = 1.0 / (eps2 * eps2 * h0)
    td, vd, revd, costd = descent(vh, eps2, b)          # first dump
    ts, vs = rise(eps2, 2 * eps2)
    tm, vm, revm, costm = descent(2 * eps2, eps2, b)     # maintenance descent
    trep, flrep = ts + tm, revm - costm                  # flrep < 0
    tR_hi, vR_hi = rise(eps2, vh)
    tR_lo, _ = rise(2 * eps2, vh)
    # mean low-regime duration T_L from the conservative flow balance Pi_low = F
    TL = (Phi * TH - costd + flrep - F * (TH + tR_hi)) / (F - flrep / trep)
    num = Phi * TH - costd + flrep * (TL / trep + 1)
    Pi_low = num / (TH + TL + tR_hi)
    V_up = (vh * TH + vh * td + 2 * eps2 * TL + vR_hi) / (TH + TL + tR_lo)
    # central values (rate based, low regime treated as an exact sawtooth)
    Pi_c = (Phi * TH + revd - costd + flrep * TL / trep) / (TH + TL + tR_hi)
    V_c = (vh * TH + vd + (vs + vm) / trep * TL + vR_hi) / (TH + TL + tR_hi)
    lemma_cost = 4 * math.sqrt(2 / math.pi) * KAP * SZ * math.sqrt(eps2 * h0)
    return dict(F=F, TL=TL, Pi_low=Pi_low, V_up=V_up, Pi_c=Pi_c, V_c=V_c,
                costd=costd, costm=costm, lemma_cost=lemma_cost)


# ---------------------------------------------------------------- S2b
def mc_clockless(seed):
    """Order-flow-triggered three-regime rule, exact discrete-time model."""
    rng = np.random.default_rng(seed)
    ellG, vh = constants()
    N, dt, T = 3000, 2e-3, 240.0
    n = int(T / dt)
    phi = math.exp(-A * dt)
    s = math.sqrt(V0 * (1 - phi * phi))
    bH = SZ * math.sqrt(SIG - 2 * A * vh) / vh
    bL, RH, RL = 6.0, 1.5, 1.0
    mu = rng.normal(0, math.sqrt(V0), N)
    m = np.zeros(N)
    g = np.full(N, V0)
    reg = np.full(N, 2)            # 0 harvest, 1 low, 2 ramp
    zeta = np.zeros(N)
    acc = np.zeros((6, N))
    burn = int(40 / dt)
    for i in range(n):
        beta = np.where(reg == 0, bH, np.where(reg == 1, bL, 0.0))
        e = mu - m
        x = beta * e
        if i >= burn:
            acc[0] += e * e
            acc[1] += g
            acc[2] += x * e - KAP * np.abs(x)
            acc[3] += beta * g - KAP * np.abs(beta) * np.sqrt(2 * g / math.pi)
            acc[4] += (e * e / g) ** 2
            acc[5] += e * e / g
        dq = x * dt + SZ * math.sqrt(dt) * rng.standard_normal(N)
        gain = g * beta * dt / (beta * beta * dt * dt * g + SZ * SZ * dt)
        m = m + gain * dq
        g = g - gain * beta * dt * g
        zeta = zeta + dq / SZ
        # regime switches: measurable with respect to the order flow only
        ex0 = (reg == 0) & (np.abs(zeta) >= RH)
        ex1 = (reg == 1) & (np.abs(zeta) >= RL)
        reg = np.where(ex0, 1, reg)
        reg = np.where(ex1, 2, reg)
        zeta = np.where(ex0 | ex1, 0.0, zeta)
        mu = phi * mu + s * rng.standard_normal(N)
        m = phi * m
        g = phi * phi * g + s * s
        up = (reg == 2) & (g >= vh)
        reg = np.where(up, 0, reg)
        zeta = np.where(up, 0.0, zeta)
    return acc / (n - burn)


# ---------------------------------------------------------------- S3
def ray_paths(seed, ellG):
    rng = np.random.default_rng(seed)
    kp = 2 * K / math.pi
    theta = lambda v: max(0.0, 1 - math.sqrt(2 * kp / v))
    qf = lambda v: SZ * theta(v) / (2 * math.sqrt(SIG - 2 * A * v))
    worst = -1e9
    for _ in range(60):
        dt, n = 2e-3, 100000
        v0 = rng.uniform(0.02, 1.9) if rng.random() < 0.5 else rng.uniform(0.2, 0.4)
        G0 = integrate.quad(qf, 0, v0, limit=200)[0]
        v, tot, zeta, beta = v0, 0.0, 0.0, rng.uniform(0, 6)
        dW = rng.standard_normal(n) * math.sqrt(dt)
        for i in range(n):
            zeta += dW[i]
            if abs(zeta) > 0.7:            # switch on an order-flow exit time
                zeta = 0.0
                hold = SZ * math.sqrt(max(SIG - 2 * A * v, 0.0)) / v
                beta = rng.choice([0.0, hold, hold, rng.uniform(0, 2) * hold, rng.uniform(8, 60)])
            y = beta * beta * v * v / SZ ** 2
            f = beta * v - KAP * beta * math.sqrt(2 * v / math.pi)
            tot += (f - ellG * v) * dt
            v = max(v + (SIG - 2 * A * v - y) * dt, 1e-9)
        worst = max(worst, tot - G0)
    return worst


def ray_hold(ellG, vh):
    """Tightness: holding v_h forever gives int(f - ell_G v) = 0 exactly."""
    return phiG(vh) - ellG * vh


# ---------------------------------------------------------------- S4
def mc_decoy_exact(seed):
    """Decoy profile as an exact discrete-time Bayesian model.

    Hidden: Y (Ornstein-Uhlenbeck), one private coin per cycle. Public: Q.
    Tracking slots: x = beta (Y - Yhat). Harvest slots: x = eta 1{liar}.
    The fundamental is mu = Y - 2 sum_i 1{liar_i} K_i.
    """
    rng = np.random.default_rng(seed)
    N, dt, P, ncyc = 20000, 5e-3, 2.0, 8
    spc = int(round(P / dt))
    q, M, L, beta_tr = 0.15, 1.2, 0.5, 40.0
    phi = math.exp(-A * dt)
    s = math.sqrt(V0 * (1 - phi * phi))
    D = 1 + ncyc + 1
    Y = rng.normal(0, math.sqrt(V0), N)
    mu = Y.copy()
    m = np.zeros((N, D))
    C = np.zeros((D, D))
    C[0, 0] = V0
    liar = np.zeros((N, ncyc), dtype=bool)
    ell = np.full((N, ncyc), math.log(q / (1 - q)))
    stopped = np.zeros(N, dtype=bool)
    Yhat_start = np.zeros(N)
    names = ["e", "e*Yhat", "e*w*sgnK", "e2", "condvar", "rev_h", "rev_h_formula",
             "rev_t", "rev_t_formula", "liar-w", "(liar-w)*|K|", "d2", "profit_h"]
    acc = np.zeros((len(names), N))
    cnt = 0
    for j in range(ncyc):
        # cycle start: new coin, augment the state by S_j = Y at the start
        liar[:, j] = rng.random(N) < q
        m[:, 1 + j] = m[:, 0]
        C[1 + j, :] = C[0, :]
        C[:, 1 + j] = C[:, 0]
        C[1 + j, 1 + j] = C[0, 0]
        stopped[:] = False
        Yhat_start = m[:, 0].copy()
        eps = np.where(liar[:, j], -1.0, 1.0)
        for i in range(spc):
            t = i * dt
            track = (i % 20) < 6
            # linear functionals k_i with K_i = k_i . Z
            kv = np.zeros((j + 1, D))
            for c in range(j):
                dec = math.exp(-A * ((j - 1 - c) * P + t))
                kv[c, 1 + c + 1] = dec
                kv[c, 1 + c] = -dec * math.exp(-A * P)
            kv[j, 0] = 1.0
            kv[j, 1 + j] = -math.exp(-A * t)
            w = 1.0 / (1.0 + np.exp(-ell[:, :j + 1]))
            Kh = m @ kv.T                                   # N x (j+1)
            p = m[:, 0] - 2 * np.sum(w * Kh, axis=1)
            e = mu - p
            Ktil = m[:, 0] - math.exp(-A * t) * Yhat_start
            if track:
                beta, eta = beta_tr, np.zeros(N)
            else:
                beta = 0.0
                on = (t >= P / 2) & (np.abs(Ktil) >= L) & (~stopped)
                eta = np.where(on, -M * np.sign(Ktil), 0.0)
            x = beta * (Y - m[:, 0]) + eta * liar[:, j]
            if j >= 2 and i % 4 == 0:
                cnt += 1
                wj = w[:, j]
                Ck = kv @ C                                   # (j+1) x D
                kCk = Ck @ kv.T
                cv = C[0, 0] - 4 * np.sum(w * Ck[:, 0][None, :], axis=1)
                ww = w[:, :, None] * w[:, None, :]
                idx = np.arange(j + 1)
                ww[:, idx, idx] = w
                cv = cv + 4 * np.einsum("nij,ij->n", ww, kCk)
                cv = cv + 4 * np.sum(w * (1 - w) * Kh ** 2, axis=1)
                acc[0] += e
                acc[1] += e * m[:, 0]
                acc[2] += e * wj * np.sign(Ktil)
                acc[3] += e * e
                acc[4] += cv
                acc[5] += eta * liar[:, j] * e
                acc[6] += -2 * eta * wj * (1 - wj) * Kh[:, j]
                acc[7] += beta * (Y - m[:, 0]) * e
                acc[8] += beta * (C[0, 0] - 2 * np.sum(w * Ck[:, 0][None, :], axis=1))
                acc[9] += liar[:, j] - wj
                acc[10] += (liar[:, j] - wj) * np.abs(Ktil)
                acc[11] += (mu - Y) ** 2
                acc[12] += eta * liar[:, j] * e - KAP * np.abs(eta) * liar[:, j]
            dq = x * dt + SZ * math.sqrt(dt) * rng.standard_normal(N)
            if track:
                c0 = C[:, 0].copy()
                gain = c0 * beta * dt / (beta * beta * dt * dt * C[0, 0] + SZ * SZ * dt)
                m = m + dq[:, None] * gain[None, :]
                C = C - np.outer(gain, c0) * beta * dt
            else:
                ell[:, j] += (eta * dq - 0.5 * eta * eta * dt) / SZ ** 2
                stopped |= ell[:, j] >= 0.0
            xi = rng.standard_normal(N)
            Y = phi * Y + s * xi
            mu = phi * mu + eps * s * xi
            m[:, 0] *= phi
            C[0, :] *= phi
            C[:, 0] *= phi
            C[0, 0] += s * s
    return names, acc / cnt, q


# ---------------------------------------------------------------- S6
def mc_decoy_full(args):
    """Full decoy cycle as an exact discrete-time Bayesian model with unequal
    steps: harvest steps of length dth, impulsive tracking bursts and an
    impulsive coin disclosure at the end of each cycle (length db each)."""
    seed, q, TR, TH, dth = args
    rng = np.random.default_rng(seed)
    N, ncyc, first = 10000, 10, 3
    P = TR + TH
    nh = int(round(P / dth))
    db = 1e-14
    rho = 4.0 / dth                       # burst precision
    ub = SZ * math.sqrt(rho * db)         # beta * db
    uD = SZ * math.sqrt(60.0 * db)        # disclosure: likelihood shift 60
    lam = math.log((1 - q) / q)
    M = SZ * math.sqrt(lam / TH)
    D = 1 + ncyc + 1
    Y = rng.normal(0, math.sqrt(V0), N)
    mu = Y.copy()
    m = np.zeros((N, D))
    C = np.zeros((D, D))
    C[0, 0] = V0
    liar = np.zeros((N, ncyc), dtype=bool)
    ell = np.full((N, ncyc), -lam)
    acc = np.zeros((6, N))
    T = 0.0

    def state(j, t):
        kv = np.zeros((j + 1, D))
        for c in range(j):
            dec = math.exp(-A * ((j - 1 - c) * P + t))
            kv[c, 1 + c + 1] = dec
            kv[c, 1 + c] = -dec * math.exp(-A * P)
        kv[j, 0] = 1.0
        kv[j, 1 + j] = -math.exp(-A * t)
        w = 1.0 / (1.0 + np.exp(-np.clip(ell[:, :j + 1], -700, 700)))
        Kh = m @ kv.T
        p = m[:, 0] - 2 * np.sum(w * Kh, axis=1)
        return kv, w, Kh, p

    def condvar(kv, w, Kh):
        j1 = kv.shape[0]
        Ck = kv @ C
        kCk = Ck @ kv.T
        cv = C[0, 0] - 4 * np.sum(w * Ck[:, 0][None, :], axis=1)
        ww = w[:, :, None] * w[:, None, :]
        idx = np.arange(j1)
        ww[:, idx, idx] = w
        return cv + 4 * np.einsum("nij,ij->n", ww, kCk) + 4 * np.sum(w * (1 - w) * Kh ** 2, axis=1)

    def advance(dt, eps):
        nonlocal Y, mu, C
        phi = math.exp(-A * dt)
        s_ = math.sqrt(V0 * (1 - phi * phi))
        xi = rng.standard_normal(N)
        Y = phi * Y + s_ * xi
        mu = phi * mu + eps * s_ * xi
        m[:, 0] *= phi
        C[0, :] *= phi
        C[:, 0] *= phi
        C[0, 0] += s_ * s_

    for j in range(ncyc):
        liar[:, j] = rng.random(N) < q
        m[:, 1 + j] = m[:, 0]
        C[1 + j, :] = C[0, :]
        C[:, 1 + j] = C[:, 0]
        C[1 + j, 1 + j] = C[0, 0]
        stopped = np.zeros(N, dtype=bool)
        Ys = m[:, 0].copy()
        eps = np.where(liar[:, j], -1.0, 1.0)
        rec = j >= first
        for i in range(nh):
            t = i * dth
            # impulsive tracking burst: x = beta (Y - Yhat) for a time db
            kv, w, Kh, p = state(j, t)
            e = mu - p
            dy = Y - m[:, 0]
            if rec:
                acc[2] += ub * dy * e - KAP * ub * np.abs(dy)
            dq = ub * dy + SZ * math.sqrt(db) * rng.standard_normal(N)
            c0 = C[:, 0].copy()
            gain = c0 * ub / (ub * ub * C[0, 0] + SZ * SZ * db)
            m += dq[:, None] * gain[None, :]
            C -= np.outer(gain, c0) * ub
            advance(db, eps)
            # harvest step of length dth
            kv, w, Kh, p = state(j, t)
            e = mu - p
            wj = w[:, j]
            Ktil = m[:, 0] - math.exp(-A * t) * Ys
            on = (t >= TR) & (~stopped) & (2 * (1 - wj) * np.abs(Ktil) >= 1.2 * KAP)
            eta = np.where(on, -M * np.sign(Ktil), 0.0)
            x = eta * liar[:, j]
            if rec:
                acc[0] += e * e * dth
                acc[1] += (x * e - KAP * np.abs(x)) * dth
                acc[4] += C[0, 0] * dth
                acc[5] += condvar(kv, w, Kh) * dth
            dq = x * dth + SZ * math.sqrt(dth) * rng.standard_normal(N)
            ell[:, j] += (eta * dq - 0.5 * eta * eta * dth) / SZ ** 2
            stopped |= ell[:, j] >= 0.0
            advance(dth, eps)
        # impulsive disclosure of the coin: x = eta_D 1{liar} for a time db
        kv, w, Kh, p = state(j, P)
        e = mu - p
        Ktil = m[:, 0] - math.exp(-A * P) * Ys
        sg = -np.where(Ktil >= 0, 1.0, -1.0)
        x_db = uD * sg * liar[:, j]
        if rec:
            acc[3] += x_db * e - KAP * np.abs(x_db)
        dq = x_db + SZ * math.sqrt(db) * rng.standard_normal(N)
        ell[:, j] += (uD * sg * dq - 0.5 * uD * uD) / (SZ ** 2 * db)
        advance(db, eps)
        if rec:
            T += P
    return acc / T


# ---------------------------------------------------------------- S5
def decoy_ideal(args):
    """Exact-tracking limit, liar world only (no rare-event sampling needed)."""
    seed, lam, TR, TH, L, margin = args
    rng = np.random.default_rng(seed)
    P = TR + TH
    N, dt = 20000, min(1e-3, P / 400, 0.04 * TH / lam)
    M = SZ * math.sqrt(lam / TH)
    phi = math.exp(-A * dt)
    s = math.sqrt(V0 * (1 - phi * phi))
    Kp = np.zeros(N)
    ell = np.full(N, -lam)
    alive = np.ones(N, dtype=bool)
    prof = np.zeros(N)
    ontime = np.zeros(N)
    varint = np.zeros(N)
    allabove = np.ones(N, dtype=bool)
    for i in range(int(round(P / dt))):
        t = i * dt
        w = 1 / (1 + np.exp(-ell))
        varint += (1 - w) * Kp ** 2 * dt
        if t >= TR:
            allabove &= np.abs(Kp) >= 3 * KAP
            on = alive & (np.abs(Kp) >= L) & (2 * (1 - w) * np.abs(Kp) >= KAP * (1 + margin))
            prof += np.where(on, M * (2 * (1 - w) * np.abs(Kp) - KAP), 0.0) * dt
            ontime += on * dt
            ell += np.where(on, M * M / (2 * SZ ** 2) * dt
                            + M / SZ * math.sqrt(dt) * rng.standard_normal(N), 0.0)
            alive &= ell < 0
        Kp = phi * Kp + s * rng.standard_normal(N)
    w = 1 / (1 + np.exp(-ell))
    tail = (1 - w) * Kp ** 2 / (2 * A)
    return (lam, prof.mean(), prof.std() / math.sqrt(N), ontime.mean(), varint.mean(),
            tail.mean(), allabove.mean(), 1 - alive.mean(), P)


def main():
    t0 = time.time()
    print("S1 constants")
    ellG, vh = constants()
    print(f"   ell_G = {ellG:.5f} at v_h = {vh:.5f}; 1/ell_G = {1/ellG:.5f}")
    check("ell_G, v_h reproduce 1.07927, 0.27268", abs(ellG - 1.07927) < 2e-5 and abs(vh - 0.27268) < 2e-5)

    print("S2 clockless cycle: renewal-reward bounds (harvest and low regimes end at")
    print("   exit times of the order flow; mean durations T_H = 1/F and T_L)")
    print("      F        T_L       Pi_low/F   V_up*ell_G/F   V_c*ell_G/F   Pi_c/F")
    rows = [clockless_cycle(F, ellG, vh) for F in (0.1, 0.05, 0.02, 0.01, 0.005, 0.002)]
    for r in rows:
        print(f"   {r['F']:7.3f} {r['TL']:11.2f} {r['Pi_low']/r['F']:10.6f} "
              f"{r['V_up']*ellG/r['F']:12.5f} {r['V_c']*ellG/r['F']:12.5f} {r['Pi_c']/r['F']:10.6f}")
    check("Pi_low >= F in every row", all(r["Pi_low"] >= r["F"] * (1 - 1e-9) for r in rows))
    check("descent costs below the bound of the descent lemma",
          all(r["costd"] <= r["lemma_cost"] and r["costm"] <= r["lemma_cost"] for r in rows))
    ex = [(r["V_up"] * ellG / r["F"] - 1) / r["F"] for r in rows]
    print("   (V_up*ell_G/F - 1)/F :", " ".join(f"{z:.3f}" for z in ex))
    check("V_up = F/ell_G + O(F^2): excess ratio bounded and ratio decreasing to 1",
          max(ex) < 3.0 and all(rows[i]["V_up"] / rows[i]["F"] > rows[i + 1]["V_up"] / rows[i + 1]["F"]
                                for i in range(len(rows) - 1)))
    check("no row below the ray bound V >= Pi/ell_G", all(r["V_c"] * ellG >= r["Pi_c"] * (1 - 1e-9) for r in rows))

    with Pool(WORKERS) as pool:
        print("S2b order-flow-triggered regimes, closed loop (4 x 3000 paths, T = 240)")
        res = pool.map(mc_clockless, [11, 12, 13, 14])
        acc = np.concatenate(res, axis=1)
        mean = acc.mean(axis=1)
        se = acc.std(axis=1) / math.sqrt(acc.shape[1])
        print(f"   <e^2> = {mean[0]:.5f} +- {se[0]:.5f};  <gamma> = {mean[1]:.5f}")
        print(f"   realised profit = {mean[2]:.5f} +- {se[2]:.5f};  conditional flow = {mean[3]:.5f}")
        print(f"   <e^2/gamma> = {mean[5]:.5f} +- {se[5]:.5f};  <(e^2/gamma)^2> = {mean[4]:.4f} +- {se[4]:.4f} (Gaussian: 3)")
        d = acc[0] - acc[1]
        check("variance calibration <e^2> = <gamma>", abs(d.mean()) < 4 * d.std() / math.sqrt(d.size))
        d = acc[2] - acc[3]
        check("profit equals the conditional Gaussian flow", abs(d.mean()) < 4 * d.std() / math.sqrt(d.size))
        check("standardised error has second moment 1 and fourth moment 3",
              abs(mean[5] - 1) < 4 * se[5] and abs(mean[4] - 3) < 4 * se[4])
        check("Pi <= ell_G V for this rule", mean[2] <= ellG * mean[0])

        print("S3 ray inequality along order-flow-adapted gain paths")
        worst = max(pool.starmap(ray_paths, [(s_, ellG) for s_ in (21, 22, 23, 24)]))
        print(f"   max over 240 paths of int(f - ell_G gamma) - G(gamma_0) = {worst:.5f}")
        check("pathwise ray inequality (Euler tolerance 2e-2)", worst <= 2e-2)
        check("equality on the path that holds v_h", abs(ray_hold(ellG, vh)) < 1e-9)

        print("S4 decoy profile, exact discrete-time Bayes (4 x 20000 paths, 8 cycles)")
        res = pool.map(mc_decoy_exact, [41, 42, 43, 44])
        names = res[0][0]
        q = res[0][2]
        acc = np.concatenate([r[1] for r in res], axis=1)
        n = acc.shape[1]
        mean = acc.mean(axis=1)
        se = acc.std(axis=1) / math.sqrt(n)
        for nm, mm, ss in zip(names, mean, se):
            print(f"   {nm:16s} {mm:+.6f} +- {ss:.6f}")
        z = lambda d: abs(d.mean()) / (d.std() / math.sqrt(n))
        check("price is unbiased: E e = 0", z(acc[0]) < 4, f"z = {z(acc[0]):.2f}")
        check("E[e Yhat] = 0", z(acc[1]) < 4, f"z = {z(acc[1]):.2f}")
        check("E[e w sign K] = 0", z(acc[2]) < 4, f"z = {z(acc[2]):.2f}")
        check("E e^2 = E[conditional variance formula]", z(acc[3] - acc[4]) < 4, f"z = {z(acc[3]-acc[4]):.2f}")
        check("harvest revenue = 2 M w (1-w) |Khat| formula", z(acc[5] - acc[6]) < 4, f"z = {z(acc[5]-acc[6]):.2f}")
        check("tracking revenue = formula", z(acc[7] - acc[8]) < 4, f"z = {z(acc[7]-acc[8]):.2f}")
        check("coin posterior calibrated", z(acc[9]) < 4 and z(acc[10]) < 4,
              f"z = {z(acc[9]):.2f}, {z(acc[10]):.2f}")
        check("E (mu - Y)^2 <= 4 q V0 and E e^2 <= E (mu - Yhat)^2 bound",
              mean[11] <= 4 * q * V0 and mean[3] <= (2 * math.sqrt(q * V0) + math.sqrt(0.1)) ** 2,
              f"E d^2 = {mean[11]:.4f} vs 4qV0 = {4*q*V0:.4f}")
        check("harvest profit positive", mean[12] > 4 * se[12])

        print("S5 decoy profile, exact-tracking limit (liar world, 4 x 20000 cycles per q)")
        TR, TH, L = 1.0, 1.0, 2 * KAP
        P = TR + TH
        print(f"   T_R = {TR}, T_H = {TH}, L = 2 kappa, M = sigma sqrt(lambda/T_H), lambda = ln((1-q)/q)")
        print("      q       lambda   Pi/(q sqrt(lam))   V/q    V/q (disclosed)   V sqrt(lam)/Pi   P(stopped)   p1")
        table = []
        for expo in (2, 4, 8, 16, 32, 64):
            qv = 10.0 ** (-expo)
            lam = math.log((1 - qv) / qv)
            rr = pool.map(decoy_ideal, [(100 * expo + c, lam, TR, TH, L, 0.0) for c in range(4)])
            prof = np.mean([r[1] for r in rr])
            vint = np.mean([r[4] for r in rr])
            tail = np.mean([r[5] for r in rr])
            p1 = np.mean([r[6] for r in rr])
            stp = np.mean([r[7] for r in rr])
            Pi_q = prof / P                     # Pi / q
            V_q = 4 * (vint + tail) / P         # V / q
            V_q_disc = 4 * vint / P
            table.append((qv, lam, Pi_q, V_q, V_q_disc, p1, stp))
            print(f"   1e-{expo:<3d} {lam:8.2f} {Pi_q/math.sqrt(lam):14.4f} {V_q:9.4f} {V_q_disc:12.4f} "
                  f"{V_q*math.sqrt(lam)/Pi_q:16.3f} {stp:11.4f} {p1:8.4f}")
        check("V/q <= 4 V0 in every row", all(r[3] <= 4 * V0 * 1.02 for r in table))
        c = [r[2] / math.sqrt(r[1]) for r in table]
        check("Pi/(q sqrt(lambda)) bounded below and nondecreasing in the tail", min(c) > 0.05 and c[-1] >= c[0])
        proof_lb = [SZ * math.sqrt(r[1] * TH) * KAP * (r[5] - math.exp(-r[1] / 8)) / P for r in table]
        check("Pi/q above the lower bound of the proof",
              all(r[2] >= lb * (1 - 0.1) for r, lb in zip(table, proof_lb)),
              "bounds " + " ".join(f"{lb:.3f}" for lb in proof_lb))
        # sharper form of the same bound: the proof uses P(on_t) pointwise in t, so the
        # path probability p1 can be replaced by the time average pi_1 of the Gaussian
        # probabilities P(|K_s| >= L + kappa), s in [T_R, P] (quadrature, no sampling)
        sdK = lambda s_: math.sqrt(V0 * (1 - math.exp(-2 * A * s_)))
        pi1 = integrate.quad(lambda s_: math.erfc((L + KAP) / sdK(s_) / math.sqrt(2)), TR, P)[0] / TH
        sharp_lb = [SZ * math.sqrt(r[1] * TH) * (L - KAP) * (pi1 - math.exp(-r[1] / 8)) / P for r in table]
        print(f"   pi_1 = {pi1:.4f} (path probability p1 = {np.mean([r[5] for r in table]):.4f})")
        check("Pi/q above the pointwise form of the lower bound",
              all(r[2] >= lb for r, lb in zip(table, sharp_lb)),
              "bounds " + " ".join(f"{lb:.3f}" for lb in sharp_lb))
        ratio = [r[3] / r[2] for r in table]
        check("V/Pi decreases along q -> 0", all(ratio[i] > ratio[i + 1] for i in range(len(ratio) - 1)),
              " ".join(f"{x:.3f}" for x in ratio))
        Cdec = table[-1][3] * math.sqrt(table[-1][1]) / table[-1][2]
        Cdisc = table[-1][4] * math.sqrt(table[-1][1]) / table[-1][2]
        print(f"   constant V sqrt(lambda)/Pi at the last row: {Cdec:.2f} (with coin disclosure {Cdisc:.2f})")
        print(f"   crossover with the Gaussian burst slope 1/ell_G = {1/ellG:.4f}: lambda > {(Cdec*ellG)**2:.0f}"
              f" (with disclosure {(Cdisc*ellG)**2:.0f}), i.e. q < exp(-{(Cdec*ellG)**2:.0f})")

        print("S5b parameter scan at q = 1e-32 (rule: trade while w < 1/2 and 2(1-w)|K| >= 1.2 kappa;")
        print("    coin disclosed at the end of the cycle, exact-tracking limit)")
        lam = math.log(1e32)
        best = None
        for TR_ in (0.00625, 0.0125, 0.025, 0.05, 0.1):
            for TH_ in (0.0075, 0.015, 0.03, 0.06, 0.125):
                rr = pool.map(decoy_ideal, [(7000 + c, lam, TR_, TH_, 0.0, 0.2) for c in range(4)])
                prof = np.mean([r[1] for r in rr]); vint = np.mean([r[4] for r in rr]); P_ = TR_ + TH_
                cst = 4 * vint * math.sqrt(lam) / prof
                if best is None or cst < best[0]:
                    best = (cst, TR_, TH_, prof / P_ / math.sqrt(lam), 4 * vint / P_)
        print(f"   best constant V sqrt(lambda)/Pi = {best[0]:.3f} at T_R = {best[1]}, T_H = {best[2]}"
              f" (Pi/(q sqrt(lam)) = {best[3]:.3f}, V/q = {best[4]:.3f})")
        check("scan optimum is interior to the grid", best[1] not in (0.00625, 0.1) and best[2] not in (0.0075, 0.125))
        print("   finite q at these parameters, against the Gaussian burst value F/ell_G + 0.366 F^2:")
        print("      q        F = Pi        V          V/F     Gaussian burst V/F")
        wins = []
        for expo in (1, 2, 3, 4, 6, 8, 12):
            qv = 10.0 ** (-expo)
            lam = math.log((1 - qv) / qv)
            rr = pool.map(decoy_ideal, [(9000 + 10 * expo + c, lam, best[1], best[2], 0.0, 0.2) for c in range(4)])
            P_ = best[1] + best[2]
            Fv = qv * np.mean([r[1] for r in rr]) / P_
            Vv = qv * 4 * np.mean([r[4] for r in rr]) / P_
            gb = 1 / ellG + 0.366 * Fv
            wins.append((qv, Vv / Fv, gb))
            print(f"   1e-{expo:<3d} {Fv:12.4e} {Vv:12.4e} {Vv/Fv:8.4f} {gb:10.4f}")
        check("V/F decreasing in the table", all(wins[i][1] > wins[i + 1][1] for i in range(len(wins) - 1)))
        check("V/F below the Gaussian slope 1/ell_G at the smallest q", wins[-1][1] < 1 / ellG)

        print("S6 decoy profile, full closed loop with impulsive tracking bursts and coin disclosure,")
        print("   exact discrete-time Bayes, all costs included (4 x 10000 paths, cycles 3 to 9)")
        print("      q     Pi (all flows)        V = <e^2>      V/Pi    harvest    bursts   disclosure   <gamma>   ideal-limit Pi, V")
        for qv, dth in ((0.1, 1.25e-3), (0.01, 2.5e-4)):
            lam = math.log((1 - qv) / qv)
            rr = pool.map(mc_decoy_full, [(600 + c, qv, best[1], best[2], dth) for c in range(4)])
            acc = np.concatenate(rr, axis=1)
            mean = acc.mean(axis=1); se = acc.std(axis=1) / math.sqrt(acc.shape[1])
            ri = pool.map(decoy_ideal, [(650 + c, lam, best[1], best[2], 0.0, 0.2) for c in range(4)])
            P_ = best[1] + best[2]
            Fi = qv * np.mean([r[1] for r in ri]) / P_; Vi = qv * 4 * np.mean([r[4] for r in ri]) / P_
            Pi = mean[1] + mean[2] + mean[3]
            sePi = (acc[1] + acc[2] + acc[3]).std() / math.sqrt(acc.shape[1])
            print(f"   {qv:6.3f} {Pi:9.5f} +- {sePi:.5f} {mean[0]:9.5f} +- {se[0]:.5f} {mean[0]/Pi:7.4f} "
                  f"{mean[1]:9.5f} {mean[2]:9.2e} {mean[3]:9.2e} {mean[4]:9.2e}   {Fi:.5f}, {Vi:.5f}")
            check(f"q = {qv}: closed-loop Pi within 15% of the ideal limit", abs(Pi / Fi - 1) < 0.15)
            check(f"q = {qv}: closed-loop V <= ideal-limit V + 3 <gamma> + 10%", mean[0] <= 1.1 * Vi + 3 * mean[4])
            check(f"q = {qv}: V/Pi below the Gaussian linear optimum 1/ell_G", mean[0] / Pi < 1 / ellG,
                  f"({mean[0]/Pi:.4f} < {1/ellG:.4f})")
            d = acc[0] - acc[5]
            zz = abs(d.mean()) / (d.std() / math.sqrt(d.size))
            check(f"q = {qv}: E e^2 equals the conditional variance formula", zz < 4,
                  f"({mean[0]:.6f} vs {mean[5]:.6f}, z = {zz:.2f})")

    print(f"done in {time.time()-t0:.0f} s; {sum(OK)}/{len(OK)} checks passed")
    sys.exit(0 if all(OK) else 1)


if __name__ == "__main__":
    main()
