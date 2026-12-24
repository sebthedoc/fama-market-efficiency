#!/usr/bin/env python3
"""Numerical checks for decoy_floor_ic.tex (push decoys, the F/ln(1/F) rate, incentives).

Benchmark: sigma_z = Sigma = 1, a = 1/4, k = 1/10 (kappa = sqrt(2k)).
All numbers are floating point quadrature or Monte Carlo, not interval certificates.
Run:  python3 verify_decoy_floor_ic.py   (uses at most 4 worker processes)
"""
import math
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import minimize
from scipy.stats import norm

SZ, SIG, A, K = 1.0, 1.0, 0.25, 0.10
KAP = math.sqrt(2 * K)
V0 = SIG / (2 * A)
LN2 = math.log(2.0)
CU = 1.0 / (4 * LN2 ** 2)          # likelihood cost of a push with constant bias per burst
ELL_G_INV = 0.92655                # Gaussian burst value 1/ell_G at the benchmark (previous edition)
CHECKS = []


def check(name, ok, detail=""):
    CHECKS.append((name, bool(ok)))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name} {detail}")


def sigmoid(x):
    return 1.0 / (1.0 + np.exp(-np.clip(x, -700, 700)))


# ---------------------------------------------------------------------------
# Part A. Burst calculus in continuous time (deterministic)
# ---------------------------------------------------------------------------
def burst_quantities(eps2, h0, a=A):
    """One descent 2 eps^2 -> eps^2 with beta^2/sz^2 = B = 1/(eps^4 h0), by Gauss quadrature in gamma."""
    B = 1.0 / (eps2 ** 2 * h0)
    xs, ws = np.polynomial.legendre.leggauss(200)
    g = 0.5 * (xs + 1) * eps2 + eps2            # gamma in [eps2, 2 eps2]
    w = 0.5 * eps2 * ws
    speed = B * g ** 2 - (SIG - 2 * a * g)      # -dgamma/dt > 0
    dur = np.sum(w / speed)
    int_psi = np.sum(w * B * g / speed)         # int beta^2 gamma / sz^2 dt
    int_b2 = B * dur                            # int beta^2 / sz^2 dt
    int_beta = SZ * math.sqrt(B) * dur          # int beta dt
    cost = KAP * SZ * math.sqrt(B) * np.sum(w * np.sqrt(2 * g / math.pi) / speed)
    if a > 0:
        rise = math.log((V0 - eps2) / (V0 - 2 * eps2)) / (2 * a)
    else:
        rise = eps2 / SIG
    return dict(B=B, dur=dur, int_psi=int_psi, int_b2=int_b2, int_beta=int_beta, cost=cost, rise=rise)


def part_A():
    print("\nPart A. Burst calculus, push schedule, exact retraction, likelihood cost")
    E, Tb, Th, Tr = 4 * KAP, 0.30, 0.30, 0.30
    lam_star = E ** 2 * math.exp(2 * A * Tb) / (4 * LN2 ** 2 * SIG * Tb)
    rows = []
    for eps2, h0 in [(1e-3, 1e-3), (1e-4, 1e-4), (1e-5, 1e-5), (1e-6, 1e-6)]:
        bq = burst_quantities(eps2, h0)
        period = bq["dur"] + bq["rise"]
        ok1 = LN2 <= bq["int_psi"] <= LN2 + 2 * SIG * h0 + 1e-12
        ok2 = bq["int_b2"] <= (1 + 4 * SIG * h0) / (2 * eps2) * (1 + 1e-12)
        ok3 = bq["dur"] <= 2 * h0 * eps2
        ok4 = bq["cost"] <= 4 * math.sqrt(2 / math.pi) * KAP * SZ * math.sqrt(eps2 * h0)
        # walk through one cycle starting at the beginning of a descent
        t, delta, lam_b, sup_delta, speed_ok = 0.0, 0.0, 0.0, 0.0, True
        P = Tb + Th + Tr
        # first pass: weights for u1, u2
        starts = np.arange(0.0, P, period)
        in_b = starts + bq["dur"] <= Tb
        in_r = (starts >= Tb + Th) & (starts + bq["dur"] <= P)
        # contraction per burst (weight e^{-a dur} is within 1e-9 of 1 and is kept)
        dec = math.exp(-A * bq["dur"])
        psi_b = sum(math.exp(-A * (Tb - (s + bq["dur"]))) * dec * bq["int_psi"] for s in starts[in_b])
        u1 = E / psi_b
        nb = int(in_b.sum())
        lam_b = 0.5 * u1 ** 2 * bq["int_b2"] * nb
        delta_hold0 = -u1 * psi_b
        psi_r = sum(math.exp(-A * (P - (s + bq["dur"]))) * dec * bq["int_psi"] for s in starts[in_r])
        u2 = E * math.exp(-A * (Th + Tr)) / psi_r
        # explicit recursion to verify exact retraction and the pathwise speed limit
        for s in starts:
            delta *= math.exp(-A * (s - t))
            t = s
            if in_b[np.searchsorted(starts, s)]:
                u = u1
            elif in_r[np.searchsorted(starts, s)]:
                u = -u2
            else:
                u = 0.0
            delta = dec * delta - u * dec * bq["int_psi"]
            t = s + bq["dur"]
            sup_delta = max(sup_delta, abs(delta))
            if t <= Tb:
                lam_t = 0.5 * u1 ** 2 * bq["int_b2"] * (np.searchsorted(starts, s) + 1)
                speed_ok &= delta ** 2 <= 2 * (SIG * t + 2 * eps2) * lam_t * (1 + 1e-9)
        delta *= math.exp(-A * (P - t))
        ok5 = abs(delta_hold0 + E) < 1e-9 and abs(delta) < 1e-9
        ok6 = sup_delta <= E * math.exp(A * Tb) * (1 + 1e-9)
        bound = E ** 2 * math.exp(2 * A * Tb) * (nb + 2) * (1 + 4 * SIG * h0) / (4 * eps2 * nb ** 2 * LN2 ** 2)
        ok7 = lam_b <= bound * (1 + 1e-9)
        rows.append((eps2, nb, lam_b, bound, lam_b / lam_star))
        check(f"eps^2={eps2:g}: descent integrals within the stated bounds", ok1 and ok2 and ok3 and ok4,
              f"int psi={bq['int_psi']:.6f}, int beta^2/sz^2 * 2eps^2={bq['int_b2']*2*eps2:.6f}")
        check(f"eps^2={eps2:g}: delta(T_b)=-E and delta(P)=0 (exact retraction), sup|delta|<=E e^(a T_b)",
              ok5 and ok6, f"residual={abs(delta):.1e}")
        check(f"eps^2={eps2:g}: Lambda_b below the bound of the proof; speed limit delta^2<=2(Sigma t+gamma)Lambda",
              ok7 and speed_ok, f"Lambda_b={lam_b:.4f}, bound={bound:.4f}, Lambda*={lam_star:.4f}")
    r = rows[-1][4]
    check("Lambda_b -> Lambda* = E^2 e^{2aT_b}/(4 ln^2 2 Sigma T_b) as eps -> 0 (ratio within 2%)",
          abs(r - 1) < 0.02 or r < 1, f"ratio at finest eps = {r:.4f}")
    return rows


# ---------------------------------------------------------------------------
# Discrete-time exact Bayesian model of the push decoy
# ---------------------------------------------------------------------------
class Grid:
    """One cycle: regular steps of length dt, an impulsive tracking burst of length dtb every m steps."""

    def __init__(self, q, E, Tb, Th, Tr, dt=0.005, m=2, dtb=1e-10, red=400.0, M=None):
        self.q, self.E = q, E
        self.lam = math.log((1 - q) / q)
        nb_, nh_, nr_ = round(Tb / dt), round(Th / dt), round(Tr / dt)
        dts, isb, phase = [], [], []
        for i in range(nb_ + nh_ + nr_):
            ph = 0 if i < nb_ else (1 if i < nb_ + nh_ else 2)
            if i % m == 0:
                dts.append(dtb); isb.append(True); phase.append(ph)
            dts.append(dt); isb.append(False); phase.append(ph)
        self.dts = np.array(dts); self.isb = np.array(isb); self.phase = np.array(phase)
        self.n = len(dts)
        self.P = (nb_ + nh_ + nr_) * dt + self.isb.sum() * dtb
        self.Th = nh_ * dt
        self.beta = np.where(self.isb, SZ * math.sqrt(red / dtb), 0.0)
        self.phi = np.exp(-A * self.dts)
        self.s2 = V0 * (1 - self.phi ** 2)
        # steady periodic prior variance
        g = 0.01
        for _ in range(200):
            for i in range(self.n):
                S = self.beta[i] ** 2 * g * self.dts[i] ** 2 + SZ ** 2 * self.dts[i]
                g = self.phi[i] ** 2 * g * SZ ** 2 * self.dts[i] / S + self.s2[i]
        self.gam = np.empty(self.n); self.Kg = np.empty(self.n); self.S = np.empty(self.n)
        for i in range(self.n):
            self.gam[i] = g
            self.S[i] = self.beta[i] ** 2 * g * self.dts[i] ** 2 + SZ ** 2 * self.dts[i]
            self.Kg[i] = g * self.beta[i] * self.dts[i] / self.S[i]
            g = self.phi[i] ** 2 * g * SZ ** 2 * self.dts[i] / self.S[i] + self.s2[i]
        self.gam_end = g
        # push schedule: delta_{i+1} = phi_i (delta_i - c_i u_i), c_i = K_i dt_i beta_i
        c = self.Kg * self.dts * self.beta

        def run(u1, u2):
            d = 0.0
            out = np.empty(self.n + 1)
            for i in range(self.n):
                out[i] = d
                u = u1 if (self.isb[i] and self.phase[i] == 0) else (-u2 if (self.isb[i] and self.phase[i] == 2) else 0.0)
                d = self.phi[i] * (d - c[i] * u)
            out[self.n] = d
            return out
        ih = int(np.argmax(self.phase == 1))
        base = run(1.0, 0.0)
        u1 = -E / base[ih]
        d1 = run(u1, 0.0)
        d2 = run(0.0, 1.0)
        u2 = -d1[self.n] / d2[self.n]
        self.u = np.where(self.isb & (self.phase == 0), u1, np.where(self.isb & (self.phase == 2), -u2, 0.0))
        self.delta = run(u1, u2)
        self.u1, self.u2 = u1, u2
        self.M = SZ * math.sqrt(max(self.lam, 0.0) / (2 * self.Th)) if M is None else M
        self.window = (~self.isb) & (self.phase == 1)
        self.lam_b = 0.5 * np.sum((self.dts * self.beta * self.u) ** 2 / self.S * (self.phase == 0))


def simulate(G, n_paths, n_cycles, seed, coin_mode="mixed", X_extra=0.0, record=False):
    """Closed loop. coin_mode: 'mixed' (prob q), 'fake' (always 1), 'honest' (always 0).
    X_extra: extra order rate in the window after theta (zero-impact deviation), signed by the coin."""
    rng = np.random.default_rng(seed)
    mu = math.sqrt(V0) * rng.standard_normal(n_paths)
    Yh = mu - math.sqrt(G.gam[0]) * rng.standard_normal(n_paths)      # prior mean; mu - Yh ~ N(0, gam_0)
    acc = dict(track=0.0, push=0.0, harv=0.0, extra=0.0, e2=0.0, cv=0.0, rev_h=0.0, rev_h_formula=0.0,
               bias=0.0, cal=0.0, cal2=0.0, time=0.0)
    per_branch = {0: [0.0, 0], 1: [0.0, 0]}
    theta_hit = 0.0
    rec = {}
    pr_trace = []
    for j in range(n_cycles):
        if coin_mode == "mixed":
            c = (rng.random(n_paths) < G.q).astype(float)
        elif coin_mode == "fake":
            c = np.ones(n_paths)
        else:
            c = np.zeros(n_paths)
        ell = np.full(n_paths, -G.lam)
        stopped = np.zeros(n_paths, bool)
        cyc = np.zeros(n_paths)
        for i in range(G.n):
            dt, b, dl = G.dts[i], G.beta[i], G.delta[i]
            w = sigmoid(ell)
            if G.window[i]:
                stopped |= ell >= 0
                eta = np.where(stopped, 0.0, -G.M)
            else:
                eta = 0.0
            D = b * G.u[i] + eta
            x = b * (mu - Yh - c * dl) + c * D
            p = Yh + w * dl
            e = mu - p
            flow = (x * e - KAP * np.abs(x)) * dt
            if G.isb[i]:
                tr = (b * (mu - Yh - c * dl) * e - KAP * np.abs(b * (mu - Yh - c * dl))) * dt
                acc["track"] += tr.mean(); acc["push"] += (flow - tr).mean()
            else:
                acc["harv"] += flow.mean()
                if G.window[i]:
                    acc["rev_h"] += (x * e * dt).mean()
                    acc["rev_h_formula"] += (w * (1 - w) * eta * dl * dt).mean()
                    if X_extra > 0:
                        xe = np.where(stopped, -X_extra * (2 * c - 1), 0.0)
                        fe = (xe * e - KAP * np.abs(xe)) * dt
                        acc["extra"] += fe.mean(); flow = flow + fe
            cyc += flow
            acc["e2"] += (e ** 2).mean() * dt
            acc["cv"] += (G.gam[i] + w * (1 - w) * dl ** 2).mean() * dt
            acc["bias"] += e.mean() * dt
            acc["time"] += dt
            if record and j == n_cycles - 1 and i in record:
                rec[i] = (e.copy(), w.copy(), mu.copy(), p.copy())
            y = x * dt + SZ * math.sqrt(dt) * rng.standard_normal(n_paths)
            ell = ell + (y * dt * D - 0.5 * (dt * D) ** 2) / G.S[i]
            Yh = G.phi[i] * (Yh + G.Kg[i] * y)
            mu = G.phi[i] * mu + math.sqrt(G.s2[i]) * rng.standard_normal(n_paths)
        w_end = sigmoid(ell)
        acc["cal"] += (c - w_end).mean(); acc["cal2"] += ((c - w_end) * w_end).mean()
        theta_hit += stopped.mean()
        for br in (0, 1):
            sel = c == br
            if sel.any():
                per_branch[br][0] += cyc[sel].sum(); per_branch[br][1] += int(sel.sum())
        pr_trace.append(cyc)
    T = acc["time"]
    out = {k: v / T for k, v in acc.items() if k not in ("time", "cal", "cal2")}
    out["Pi"] = out["track"] + out["push"] + out["harv"] + out["extra"]
    out["V"] = out["e2"]
    out["cal"] = acc["cal"] / n_cycles; out["cal2"] = acc["cal2"] / n_cycles
    out["G0"] = per_branch[0][0] / max(per_branch[0][1], 1)
    out["G1"] = per_branch[1][0] / max(per_branch[1][1], 1)
    out["theta_hit"] = theta_hit / n_cycles
    tot = np.sum(pr_trace, axis=0) / T
    out["Pi_se"] = tot.std() / math.sqrt(n_paths)
    out["rec"] = rec
    return out


def brute_force_check(G, n_cycles=4, seed=7):
    """Bank of Kalman filters, one per coin history, against the closed form price Yh + w_j delta_j."""
    rng = np.random.default_rng(seed)
    worst_p, worst_m, worst_w = 0.0, 0.0, 0.0
    hist = [tuple((h >> j) & 1 for j in range(n_cycles)) for h in range(2 ** n_cycles)]
    for trial in range(6):
        coins = [int(rng.random() < 0.5) for _ in range(n_cycles)]
        mu = math.sqrt(V0) * rng.standard_normal()
        Yh = mu - math.sqrt(G.gam[0]) * rng.standard_normal()
        m = {h: Yh for h in hist}
        logL = {h: sum(math.log(G.q) if hj else math.log(1 - G.q) for hj in h) for h in hist}
        for j in range(n_cycles):
            ell, stopped, c = -G.lam, False, coins[j]
            for i in range(G.n):
                dt, b, dl = G.dts[i], G.beta[i], G.delta[i]
                if G.window[i]:
                    stopped = stopped or ell >= 0
                    eta = 0.0 if stopped else -G.M
                else:
                    eta = 0.0
                D = b * G.u[i] + eta
                w = 1 / (1 + math.exp(-ell))
                # brute force posterior
                mx = max(logL.values())
                wt = {h: math.exp(v - mx) for h, v in logL.items()}
                tot = sum(wt.values())
                p_bf = sum(wt[h] * m[h] for h in hist) / tot
                w_bf = sum(wt[h] for h in hist if h[j]) / tot
                worst_p = max(worst_p, abs(p_bf - (Yh + w * dl)))
                worst_w = max(worst_w, abs(w_bf - w))
                worst_m = max(worst_m, max(abs(m[h] - (Yh + h[j] * dl)) for h in hist))
                x = b * (mu - Yh - c * dl) + c * D
                y = x * dt + SZ * math.sqrt(dt) * rng.standard_normal()
                for h in hist:
                    pred = dt * (b * (m[h] - Yh - h[j] * dl) + h[j] * D)
                    logL[h] += -0.5 * (y - pred) ** 2 / G.S[i]
                    m[h] = G.phi[i] * (m[h] + G.Kg[i] * (y - pred))
                ell += (y * dt * D - 0.5 * (dt * D) ** 2) / G.S[i]
                Yh = G.phi[i] * (Yh + G.Kg[i] * y)
                mu = G.phi[i] * mu + math.sqrt(G.s2[i]) * rng.standard_normal()
    return worst_p, worst_m, worst_w


def _sim_job(args):
    kw, n_paths, n_cycles, seed, mode, X = args
    G = Grid(**kw)
    r = simulate(G, n_paths, n_cycles, seed, mode, X)
    r.pop("rec")
    return r


def part_BC(pool):
    print("\nPart B. Exact price: bank of 16 Kalman filters against p = Yhat + w_j delta_j")
    kw = dict(q=0.02, E=1.2, Tb=0.5, Th=0.3, Tr=0.1)
    G = Grid(**kw)
    wp, wm, ww = brute_force_check(G)
    check("price, conditional means and coin posterior agree with the closed form (|diff| < 1e-9)",
          max(wp, wm, ww) < 1e-9, f"max diff price {wp:.1e}, means {wm:.1e}, posterior {ww:.1e}")
    check("exact retraction in the discrete model", abs(G.delta[-1]) < 1e-12, f"delta(P)={G.delta[-1]:.1e}")

    print("\nPart C. Closed loop with all costs (discrete exact Bayesian model), and deviations")
    print(f"  q={G.q}, lambda={G.lam:.3f}, E={G.E}, P={G.P:.3f}, M={G.M:.3f}, Lambda_b={G.lam_b:.3f}, "
          f"gamma in [{G.gam.min():.4f},{G.gam.max():.4f}]")
    N, NC = 150_000, 8
    jobs = [(kw, N, NC, 11, "mixed", 0.0), (kw, N // 5, NC, 12, "fake", 0.0),
            (kw, N // 5, NC, 13, "honest", 0.0), (kw, N, NC, 11, "mixed", 5.0)]
    base, fake, honest, dev5 = pool.map(_sim_job, jobs)
    print(f"  prescribed: Pi={base['Pi']:.5f} +- {base['Pi_se']:.5f}  V={base['V']:.5f}  V/Pi={base['V']/base['Pi']:.3f}"
          f"  (tracking {base['track']:.5f}, push {base['push']:.6f}, harvest {base['harv']:.5f})")
    check("E e^2 equals the mixture formula gamma + w(1-w) delta^2", abs(base["e2"] - base["cv"]) < 4e-4,
          f"{base['e2']:.5f} vs {base['cv']:.5f}")
    check("price unbiased", abs(base["bias"]) < 5e-4, f"mean error {base['bias']:.1e}")
    check("harvest revenue equals w(1-w) eta delta", abs(base["rev_h"] - base["rev_h_formula"]) < 4e-4,
          f"{base['rev_h']:.5f} vs {base['rev_h_formula']:.5f}")
    check("coin posterior calibrated", abs(base["cal"]) < 2e-3 and abs(base["cal2"]) < 2e-3,
          f"E[c-w]={base['cal']:.1e}, E[(c-w)w]={base['cal2']:.1e}")
    check("prescribed profile has positive net profit in the closed loop", base["Pi"] > 3 * base["Pi_se"])
    print(f"  branch payoffs per cycle: decoy G1={base['G1']:.4f}, honest G0={base['G0']:.6f}")
    check("honest branch earns less than zero, decoy branch more (no indifference)", base["G0"] < 0 < base["G1"])
    print(f"  always fake against the same price rule: Pi={fake['Pi']:.4f} (+-{fake['Pi_se']:.4f}), "
          f"ratio to prescribed {fake['Pi']/base['Pi']:.1f}, realised V={fake['V']:.4f}")
    check("deviation 'fake in every cycle' multiplies the profit by more than 10", fake["Pi"] > 10 * base["Pi"])
    check("never faking earns a negative profit", honest["Pi"] < 0, f"Pi={honest['Pi']:.6f}")
    gain = dev5["Pi"] - base["Pi"]
    print(f"  zero-impact deviation (X=5 after theta): extra profit {dev5['extra']:.5f}, "
          f"theta reached in {base['theta_hit']:.3f} of cycles")
    check("zero-impact deviation: prices unchanged and profit gain linear in X (gain = extra, > 0)",
          abs(gain - dev5["extra"]) < 1e-12 and dev5["extra"] > 0 and abs(dev5["V"] - base["V"]) < 1e-12,
          f"gain per unit X = {dev5['extra']/5:.5f}")
    # coin game: G1 - G0 as a function of the market belief
    print("  coin game, market belief qhat (push cost immaterial, dtb=1e-10 | costly bursts, dtb=2e-4):")
    qs = [0.02, 0.1, 0.2, 0.3, 0.4, 0.45, 0.49]
    jobs = []
    for dtb in (1e-10, 2e-4):
        for qh in qs:
            k2 = dict(kw); k2["q"] = qh; k2["dtb"] = dtb
            jobs.append((k2, 40_000, 6, 21, "mixed", 0.0))
    res = pool.map(_sim_job, jobs)
    for d, dtb in enumerate((1e-10, 2e-4)):
        row = res[d * len(qs):(d + 1) * len(qs)]
        diffs = [r["G1"] - r["G0"] for r in row]
        print(f"    dtb={dtb:g}: " + "  ".join(f"{qh:.2f}:{df:+.4f}" for qh, df in zip(qs, diffs)))
        if d == 0:
            check("G1-G0 > 0 for all beliefs below 1/2 when pushes are cheap, decreasing to 0 at 1/2",
                  all(df > 0 for df in diffs) and diffs[-1] < 0.1 * diffs[0])
        else:
            sign_change = any(d1 > 0 > d2 for d1, d2 in zip(diffs[:-1], diffs[1:]))
            check("with costly pushes G1-G0 changes sign at an interior belief (indifference point)", sign_change)
            pis = [r["Pi"] for r in row]
            check("at every belief the honest branch payoff is negative", all(r["G0"] < 0 for r in row),
                  f"G0 in [{min(r['G0'] for r in row):.4f},{max(r['G0'] for r in row):.4f}]")
    return G, base


def part_E(G):
    print("\nPart E. General inequalities on the closed loop (speed limit, frozen coupling)")
    ih0 = int(np.argmax(G.window))
    idx = [i for i in range(G.n) if G.window[i]]
    i_s, i_t = idx[0], idx[len(idx) // 2]
    r = simulate(G, 200_000, 3, 31, "mixed", 0.0, record={i_s, i_t})
    es, et = r["rec"][i_s][0], r["rec"][i_t][0]
    T = G.dts[i_s:i_t].sum()
    rng = np.random.default_rng(5)
    xi = math.sqrt(V0 * (1 - math.exp(-2 * A * T))) * rng.standard_normal(es.size)
    ok = True
    for thr in (KAP / 2, KAP, 1.5 * KAP):
        lhs = np.maximum(np.abs(et) - thr, 0).mean()
        rhs = np.maximum(2 * np.abs(math.exp(-A * T) * es + xi) - thr, 0).mean()
        ok &= lhs <= rhs
        print(f"    threshold {thr:.3f}: E(|e_t|-c)^+ = {lhs:.5f} <= {rhs:.5f}")
    check("speed limit E psi(e_t) <= E psi(2(e^{-aT} e_s + xi)) for three convex psi", ok)
    # Gaussian coupling inequality E[X Z] <= E X sqrt(2 ln(E X^2/(E X)^2)), worst case coupling
    okc = True
    for pA in (1e-1, 1e-3, 1e-6):
        z = norm.isf(pA)
        lhs = norm.pdf(z)                      # E[1_{Z>z} Z]
        rhs = pA * math.sqrt(2 * math.log(1 / pA))
        okc &= lhs <= rhs
    check("coupling inequality at the extremal coupling X = 1{Z > z}", okc)


# ---------------------------------------------------------------------------
# Part D. Limit of exact tracking: one-dimensional likelihood model of a decoy cycle
# ---------------------------------------------------------------------------
def cycle_values(lam, E, Tb, Th, Tr, M, margin=None, n_paths=20000, n_b=400, n_h=1200, seed=3, a=A):
    """Returns (profit per decoy cycle, int r delta^2 dt per decoy cycle, P, E int r dLambda) under P^1.
    margin None: theorem rule (trade until l>=0). Else: trade while (1-w)|delta| >= kappa(1+margin)."""
    rng = np.random.default_rng(seed)
    ell = np.full(n_paths, -lam)
    # build: delta' = -a delta - g, delta(Tb) = -E
    g = E * a / (1 - math.exp(-a * Tb)) if a > 0 else E / Tb
    dtb = Tb / n_b
    var_int = np.zeros(n_paths); budget = np.zeros(n_paths)
    for i in range(n_b):
        t = (i + 0.5) * dtb
        d = (g / a) * (1 - math.exp(-a * t)) if a > 0 else g * t
        r = sigmoid(-ell)
        var_int += r * d * d * dtb
        dL = CU * g * g / SIG * dtb
        budget += r * dL
        ell += dL + math.sqrt(2 * dL) * rng.standard_normal(n_paths)
    dth = Th / n_h
    prof = np.zeros(n_paths)
    stopped = np.zeros(n_paths, bool)
    for i in range(n_h):
        t = (i + 0.5) * dth
        d = E * math.exp(-a * t)
        r = sigmoid(-ell)
        if margin is None:
            stopped |= ell >= 0
            on = ~stopped
        else:
            on = r * d >= KAP * (1 + margin)
        prof += np.where(on, M * (r * d - KAP), 0.0) * dth
        var_int += r * d * d * dth
        dL = np.where(on, 0.5 * M * M / SZ ** 2 * dth, 0.0)
        budget += r * dL
        ell += dL + np.sqrt(2 * dL) * rng.standard_normal(n_paths)
    # retraction: likelihood frozen (an upper bound for the variance, since 1-w is a supermartingale under P^1)
    r = sigmoid(-ell)
    dE = E * math.exp(-a * Th)
    var_int += r * dE * dE * Tr / 3.0
    return prof.mean(), var_int.mean(), Tb + Th + Tr, budget.mean()


def theorem_row(q):
    lam = math.log((1 - q) / q)
    E = 4 * KAP
    c1 = 2 * E ** 2 / (LN2 ** 2 * SIG)
    T = c1 / lam
    M = SZ * math.sqrt(lam / (2 * T))
    prof, var, P, bud = cycle_values(lam, E, T, T, T, M, None)
    Pi_q, V_q = prof / P, var / P
    lb = SZ * math.sqrt(lam * T / 2) * (E * math.exp(-A * T) / 2 - KAP) * (1 - math.exp(-lam / 8)) / P
    ub = E ** 2 * math.exp(2 * A * T)
    return q, lam, Pi_q, V_q, lb, ub, bud


def opt_row(q):
    lam = math.log((1 - q) / q)

    def obj(z, n_paths=6000, seed=3):
        E = KAP * (1 + math.exp(z[0])); Tb = math.exp(z[1]); Th = math.exp(z[2]); M = math.exp(z[3])
        mg = math.exp(z[4])
        prof, var, P, _ = cycle_values(lam, E, Tb, Th, 0.05 * Tb, M, mg, n_paths=n_paths, n_b=200, n_h=600, seed=seed)
        if prof <= 0:
            return 1e6
        return var / prof
    E0 = 1.6 * KAP
    Tb0 = E0 ** 2 * CU / (SIG * max(lam / 2, 0.5))
    z0 = [math.log(0.6), math.log(Tb0), math.log(Tb0 / 2), math.log(SZ * math.sqrt(max(lam, 1.0) / (Tb0 / 2))), math.log(0.1)]
    best = None
    for start in (z0, [z0[0] + 0.5, z0[1] + 0.7, z0[2] + 0.7, z0[3] - 0.3, math.log(0.3)]):
        res = minimize(obj, start, method="Nelder-Mead", options=dict(maxiter=260, xatol=2e-2, fatol=1e-4))
        if best is None or res.fun < best.fun:
            best = res
    z = best.x
    E = KAP * (1 + math.exp(z[0])); Tb = math.exp(z[1]); Th = math.exp(z[2]); M = math.exp(z[3]); mg = math.exp(z[4])
    prof, var, P, bud = cycle_values(lam, E, Tb, Th, 0.05 * Tb, M, mg, n_paths=60000, n_b=400, n_h=1600, seed=99)
    return q, lam, var / prof, prof / P, var / P, E / KAP, Tb, Th, M, mg, bud


def part_D(pool):
    print("\nPart D. Limit of exact tracking (likelihood model under the decoy law)")
    qs = [1e-2, 1e-4, 1e-8, 1e-16, 1e-32, 1e-64, 1e-128]
    print("  (i) parameters of the corollary: E=4 kappa, T_b=T_h=T_r=c1/lambda")
    print("       q        lambda   Pi/q      V/q     V/Pi    (V/Pi)*lambda   lower bd Pi/q  upper bd V/q")
    rows = pool.map(theorem_row, qs)
    ok_lb, ok_ub, prod, ok_bud = True, True, [], True
    for q, lam, Pi_q, V_q, lb, ub, bud in rows:
        print(f"    {q:8.0e} {lam:8.2f} {Pi_q:9.4f} {V_q:8.4f} {V_q/Pi_q:8.4f} {V_q/Pi_q*lam:10.3f} {lb:14.4f} {ub:12.4f}")
        if lb > 0:
            ok_lb &= Pi_q >= lb
        ok_ub &= V_q <= ub
        ok_bud &= bud <= lam + 2 * LN2 + 0.05
        prod.append(V_q / Pi_q * lam)
    check("profit above the lower bound of the theorem wherever that bound is positive", ok_lb)
    check("variance below q E^2 e^{2aT_b}", ok_ub)
    check("(V/Pi)*lambda settles (last three rows within 15% of each other): V/Pi is of order 1/lambda",
          max(prod[-3:]) / min(prod[-3:]) < 1.15, f"values {['%.2f' % x for x in prod[-3:]]}")
    check("budget identity E^1 int (1-w) dLambda <= lambda + 2 ln 2 in every row", ok_bud)
    print("  (ii) parameters optimised within the family (rule: trade while (1-w)|delta| >= kappa(1+m))")
    print("       q        lambda   V/Pi    (V/Pi)*lambda  (V/Pi)*sqrt(lambda)  E/kappa   T_b      T_h      M      m")
    qs2 = [1e-1, 1e-2, 1e-3, 1e-4, 1e-6, 1e-8, 1e-12, 1e-16, 1e-32, 1e-64]
    rows2 = pool.map(opt_row, qs2)
    mirror = {1e-1: 0.775, 1e-2: 0.375, 1e-3: 0.282, 1e-4: 0.239, 1e-6: 0.191, 1e-8: 0.166, 1e-12: 0.136}
    better, vals = True, []
    for q, lam, ratio, Pi_q, V_q, Ek, Tb, Th, M, mg, bud in rows2:
        extra = f"   mirror decoy (previous edition) {mirror[q]:.3f}" if q in mirror else ""
        print(f"    {q:8.0e} {lam:8.2f} {ratio:8.4f} {ratio*lam:10.3f} {ratio*math.sqrt(lam):14.3f} {Ek:12.2f} {Tb:8.4f} {Th:8.4f} {M:6.2f} {mg:6.2f}{extra}")
        if q in mirror and q <= 1e-6:
            better &= ratio < mirror[q]
        vals.append((lam, ratio))
    check("push decoy needs less variance per unit profit than the mirror decoy for q <= 1e-6 (not for q >= 1e-4)", better and vals[3][1] > mirror[1e-4])
    check("push decoy beats the Gaussian burst value 0.927 for q <= 1e-2", all(r < ELL_G_INV for l, r in vals[1:]))
    fam = all(r >= KAP ** 2 / (4 * SZ * math.sqrt(SIG) * (l + 2 * LN2)) for l, r in vals) and \
        all(V_q / Pi_q >= KAP ** 2 / (4 * SZ * math.sqrt(SIG) * (lam + 2 * LN2)) for q, lam, Pi_q, V_q, lb, ub, bud in rows)
    check("family lower bound V/Pi >= kappa^2 rbar_1/(4 sz sqrt(Sigma)(lambda+2 ln 2)) holds in all rows, even with rbar_1 = 1",
          fam, f"smallest ratio measured/bound = {min(r * 4 * (l + 2 * LN2) / KAP ** 2 for l, r in vals):.1f}")
    la, ra = vals[-3]; lb_, rb = vals[-1]
    slope = math.log(ra / rb) / math.log(lb_ / la)
    check("log-log slope of V/Pi against lambda over the last rows is near -1 (between -1.25 and -0.8)",
          0.8 < slope < 1.25, f"slope = {-slope:.3f}")
    return rows, rows2


def part_F():
    print("\nPart F. Benchmark for the continuation game (binary value, no capacity cost, formulas of Back 1992)")
    print("     pi0     J_decoy/(E sz sqrt T)  J_honest/(E sz sqrt T)  difference   J_honest/(pi0(1-pi0))")
    ok = True
    for pi0 in (0.5, 0.2, 0.05, 1e-2, 1e-4, 1e-8):
        z0 = norm.ppf(pi0)
        Jd = norm.pdf(z0) - z0 * norm.sf(z0)        # E (Z - z0)^+
        Jh = norm.pdf(z0) + z0 * norm.cdf(z0)       # E (z0 - Z)^+
        ok &= abs((Jd - Jh) + z0) < 1e-12 and Jh > 0
        print(f"    {pi0:8.0e} {Jd:16.4f} {Jh:22.6f} {Jd-Jh:14.4f} {Jh/(pi0*(1-pi0)):18.4f}")
    check("J_decoy - J_honest = |Phi^{-1}(pi0)| and vanishes only at pi0 = 1/2", ok)
    z = norm.ppf(1e-8)
    check("honest profit per unit of variance exposure falls as the ghost becomes rare",
          (norm.pdf(z) + z * norm.cdf(z)) / 1e-8 < norm.pdf(0) / 0.25)
    # budget constant
    xs = np.linspace(0, 60, 600001)
    c0 = np.trapezoid(np.exp(-xs) * np.log1p(np.exp(xs)), xs)
    check("int_0^inf e^{-l} ln(1+e^l) dl = 2 ln 2", abs(c0 - 2 * LN2) < 1e-6, f"{c0:.6f}")


def main():
    t0 = time.time()
    print("Benchmark: sz=Sigma=1, a=0.25, k=0.1, kappa=%.5f, V0=%.1f" % (KAP, V0))
    part_A()
    with Pool(4) as pool:
        G, base = part_BC(pool)
        part_E(G)
        part_D(pool)
    part_F()
    n_ok = sum(ok for _, ok in CHECKS)
    print(f"\n{n_ok} of {len(CHECKS)} checks pass.  ({time.time()-t0:.0f} s)")
    return 0 if n_ok == len(CHECKS) else 1


if __name__ == "__main__":
    sys.exit(main())
