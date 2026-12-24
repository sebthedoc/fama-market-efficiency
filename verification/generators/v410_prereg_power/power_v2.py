#!/usr/bin/env python3
"""
power_v2.py -- arm-D power under the Theorem DR6 cap. SIMULATED DATA ONLY.

Estimator, decision rule (pipeline_template.py), cell runner and MDE interpolation
(power_sim.py) are imported unchanged. The only change is the arm-D generator:

  f_in  = share of the private variance still unrevealed by the price when the
          informed trader is present      (v1: 0; DR6 sole insider: >= 1/3)
  f_out = same share after exit           (v1: 1; DR6 total exit: 1)

With f_in=0, f_out=1 the generator draws the same random numbers as v1.
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"          # one core per worker

import argparse, hashlib, json, math, sys, time
from multiprocessing import Pool

import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr
from scipy.stats import norm

import pipeline_template as pt
import power_sim as ps

_v1_generator = pt.simulate_event_contracts
F_CAP = 1.0 / 3.0          # infimum of the sole insider's unrevealed share (never attained)


def simulate_dr6(n_events, pi_exit, rng, f_in=F_CAP, f_out=1.0, **over):
    p = {**pt.DGP_DEFAULTS, **over}
    G = int(n_events)

    def split(share):
        z = np.zeros(G, dtype=np.int64)
        z[: int(round(share * G))] = 1
        return rng.permutation(z)

    T, P, M = split(p["share_treated"]), split(p["share_post"]), split(p["share_marginal"])
    rel = np.where(P == 1, rng.integers(0, p["n_post"], G), rng.integers(-p["n_pre"], 0, G))
    shocked = (T == 1) & (P == 1) & bool(p["shock"])
    v_priv = np.where(shocked, p["v_priv"] - p["d_priv"], p["v_priv"])
    v_res = np.where(shocked, p["v_res"] - p["d_res"], p["v_res"])
    v_pub = 1.0 - v_priv - v_res
    exit_ = (T == 1) & (P == 1) & (M == 1) & (rng.random(G) < pi_exit)
    informed = ~exit_
    u_pub = rng.normal(0, 1, G) * np.sqrt(v_pub)
    z_priv = rng.normal(0, 1, G)
    x = u_pub + z_priv * np.sqrt(v_priv) + rng.normal(0, 1, G) * np.sqrt(v_res)

    # split u_priv = revealed + unrevealed, independent, unrevealed share f
    f_unrev = np.where(informed, f_in, f_out)
    revealed = z_priv * np.sqrt(v_priv) * np.sqrt(1.0 - f_unrev)
    if 0.0 < f_in < 1.0 or 0.0 < f_out < 1.0:
        a, b = np.sqrt(1.0 - f_unrev), np.sqrt(f_unrev)
        z_new = rng.normal(0, 1, G)
        # rotate (z_priv, z_new) so that z_priv stays the total private component
        revealed = np.sqrt(v_priv) * a * (a * z_priv + b * z_new)

    m = 1 + rng.poisson(rng.gamma(2.0, (p["mean_markets"] - 1.0) / 2.0, G))
    ev = np.repeat(np.arange(G), m)
    n = ev.size
    k = rng.normal(0, 1, n) * np.where(T[ev] == 1, p["strike_sd_treated"], p["strike_sd_control"])
    y = (x[ev] > k).astype(float)
    f = ndtr((u_pub[ev] - k) / np.sqrt(v_priv[ev] + v_res[ev]))
    q = ndtr((u_pub[ev] + revealed[ev] - k) / np.sqrt(v_res[ev] + f_unrev[ev] * v_priv[ev]))
    sd = np.full(n, p["price_noise"])
    sd = np.sqrt(sd ** 2 + (p["post_noise"] * P[ev]) ** 2)
    if p["trend_viol"]:
        drift = p["trend_viol"] * (rel[ev] + p["n_pre"]) * ((T[ev] == 1) & (M[ev] == 1))
        sd = np.sqrt(sd ** 2 + drift ** 2)
    q = q + rng.normal(0, 1, n) * sd
    q = np.clip(np.round(q / p["tick"]) * p["tick"], 0.005, 0.995)
    f = np.clip(f, 0.001, 0.999)
    part = 3.0 + 0.8 * informed + 0.3 * (1 - M) + rng.normal(0, 0.5, G)
    hs = 0.005 + 0.02 * np.sqrt(q * (1 - q)) * np.where(informed[ev], 1.0, 1.5) \
        + np.abs(rng.normal(0, 0.002, n))
    return dict(y=y, q=q, f=f, treated=T[ev], post=P[ev], marginal=M[ev],
                rel_period=rel[ev], cl=ev, n_cl=G, participation=part[ev],
                half_spread=hs, scale=None)


pt.simulate_event_contracts = simulate_dr6       # also applies in spawned workers


# ---- closed-form population tau_M on S (no quote noise, no tick) -------------
def mean_q1q(var_signal, var_left, strike_sd):
    s = math.sqrt((var_signal + strike_sd ** 2) / var_left)
    return quad(lambda z: ndtr(s * z) * ndtr(-s * z) * norm.pdf(z), -12, 12)[0]


def analytic_tau(f_in, f_out, d_priv, d_res):
    p = pt.DGP_DEFAULTS
    def S(vp, vr, f):
        left = vr + f * vp
        return mean_q1q(1.0 - left, left, p["strike_sd_treated"])
    pre = S(p["v_priv"], p["v_res"], f_in)
    stay = S(p["v_priv"] - d_priv, p["v_res"] - d_res, f_in) - pre
    exit_ = S(p["v_priv"] - d_priv, p["v_res"] - d_res, f_out) - pre
    return dict(tau_no_exit=stay, tau_full_exit=exit_, break_even=-stay / (exit_ - stay),
                baseline_S=mean_q1q(1.0 - p["v_res"] - f_in * p["v_priv"],
                                    p["v_res"] + f_in * p["v_priv"], p["strike_sd_control"]))


# ---- scenarios ---------------------------------------------------------------
BASE = dict(f_in=F_CAP, f_out=1.0, d_priv=0.05, d_res=0.05)
SCENARIOS = {
    "cap":        ("DR6 cap (headline): sole insider f1=1/3, v1 shock", BASE),
    "f1_half":    ("Sole insider f1=1/2 (inside the cap), v1 shock", {**BASE, "f_in": 0.5}),
    "learn_same": ("f1=1/3, learnable-only shock, same public gain 0.10", {**BASE, "d_priv": 0.10, "d_res": 0.0}),
    "learn_half": ("f1=1/3, learnable-only shock, d_priv 0.05 only", {**BASE, "d_res": 0.0}),
    "dr1":        ("DR1 step 2->1: f 0 -> 1/3, v1 shock", {**BASE, "f_in": 0.0, "f_out": F_CAP}),
}
SIZES = [800, 1600, 3200, 6400, 12800, 25600]
GRID = [0.0, 0.2, 0.4, 0.5, 0.6, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95, 1.0]
GRID_SENS = [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]


def build_tasks(reps, null_reps):
    tasks = []          # (scenario, run_cell task without seed)
    for sc, (_, over) in SCENARIOS.items():
        head = sc == "cap"
        arms = ("D-S", "D-L") if head else ("D-S",)
        for G in SIZES:
            for pi in (GRID if head else GRID_SENS):
                for ak in arms:
                    tasks.append((sc, [ak, G, "N1 standard benchmark" if pi == 0 else "H1 exit", pi,
                                       dict(over), reps]))
    nulls = [
        ("N0 sharp null", 0.0, dict(shock=False)),
        ("NB boundary null (shock bites, exit at break-even)", None, {}),
        ("N1 no exit, shock bites", 0.0, {}),
        ("N2 sharp null + common post noise", 0.0, dict(shock=False, post_noise=0.05)),
        ("NX exit, worthless private info", 1.0,
         dict(v_pub=0.50, v_priv=0.02, v_res=0.48, d_priv=0.0, d_res=0.10)),
        ("N3 trend violation (design failure)", 0.0, dict(trend_viol=0.03)),
    ]
    star = analytic_tau(**BASE)["break_even"]
    for G in SIZES:
        for lab, eff, extra in nulls:
            for ak in ("D-S", "D-L"):
                tasks.append(("cap", [ak, G, lab, star if eff is None else eff,
                                      {**BASE, **extra}, null_reps]))
    return tasks


def run_one(item):
    i, sc, task = item
    return i, sc, ps.run_cell(tuple(task))


def run_all(tasks, pool, tag):
    # largest cells first so the 4 workers stay balanced
    order = sorted(range(len(tasks)), key=lambda i: -tasks[i][1][1] * tasks[i][1][5])
    out = [None] * len(tasks)
    t0 = time.time()
    for done, (i, sc, cell) in enumerate(pool.imap_unordered(
            run_one, [(i, *tasks[i]) for i in order], chunksize=1), 1):
        cell["scenario"] = sc
        out[i] = cell
        if done % 25 == 0 or done == len(tasks):
            print(f"{tag} {done}/{len(tasks)}  {time.time() - t0:.0f}s", flush=True)
    return out


def reproduce_v1(pool):
    """f_in=0, f_out=1 with the v1 seeds must give the v1 cells exactly."""
    old = json.load(open("power_results_v1.json"))
    cells = old["cells"]
    seeds = np.random.SeedSequence(old["config"]["seed"]).spawn(len(cells))
    pick = [i for i, c in enumerate(cells) if c["arm"].startswith("D") and c["size"] == 1600]
    res = pool.map(ps.run_cell, [(cells[i]["arm"], 1600, cells[i]["label"], cells[i]["effect"],
                                  {**_v1_over(cells[i]["label"]), "f_in": 0.0, "f_out": 1.0},
                                  cells[i]["reps"], seeds[i]) for i in pick], chunksize=1)
    keys = ("tau_mean", "tau_sd", "reject", "confirmed", "refuted", "uninformative")
    worst = max(abs(r[k] - cells[i][k]) for i, r in zip(pick, res) for k in keys)
    return dict(cells_compared=len(pick), quantities=list(keys), max_abs_difference=worst)


def _v1_over(label):
    return {"N0 sharp null": dict(shock=False),
            "N2 sharp null + common post noise": dict(shock=False, post_noise=0.05),
            "N3 trend violation (design failure)": dict(trend_viol=0.03),
            "NX exit, worthless private info":
                dict(v_pub=0.50, v_priv=0.02, v_res=0.48, d_priv=0.0, d_res=0.10)}.get(label, {})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--reps", type=int, default=2000)
    ap.add_argument("--null-reps", type=int, default=4000)
    ap.add_argument("--seed", type=int, default=20261223)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out", default="power_v2_results.json")
    a = ap.parse_args()
    assert a.jobs <= 4
    for _, over in SCENARIOS.values():      # DR6 / DR1 admissibility
        jump = over["f_out"] - over["f_in"]  # rise at fixed s, share of s
        assert jump <= 2 / 3 + 1e-12
        sb, sa = 0.25 - over["d_priv"], 0.25
        assert sb / sa > over["f_in"]       # no overshoot: exit can raise error
    t0 = time.time()
    with Pool(a.jobs) as pool:
        repro = reproduce_v1(pool)
        print("v1 reproduction:", repro, flush=True)
        assert repro["max_abs_difference"] < 1e-12
        tasks = build_tasks(a.reps, a.null_reps)
        seeds = np.random.SeedSequence(a.seed + 100).spawn(len(tasks))
        tasks = [(sc, t + [s]) for (sc, t), s in zip(tasks, seeds)]
        cells = run_all(tasks, pool, "cells")

        mde, checks_t = {}, []
        for sc, (_, over) in SCENARIOS.items():
            for ak in ("D-S", "D-L") if sc == "cap" else ("D-S",):
                for G in SIZES:
                    alt = sorted([c for c in cells if c["scenario"] == sc and c["arm"] == ak
                                  and c["size"] == G
                                  and c["label"] in ("H1 exit", "N1 standard benchmark")],
                                 key=lambda c: c["effect"])
                    m = ps.mde_block(alt, pt.ALPHA)
                    mde[f"{sc}|{ak}|{G}"] = m
                    for tg in ("80", "90"):
                        if m[tg]["effect"] is not None:
                            checks_t.append((sc, [ak, G, f"check {tg}", m[tg]["effect"],
                                                  dict(over), a.reps]))
        cseeds = np.random.SeedSequence(a.seed + 101).spawn(len(checks_t))
        checks = run_all([(sc, t + [s]) for (sc, t), s in zip(checks_t, cseeds)], pool, "checks")
    for c in checks:
        mde[f"{c['scenario']}|{c['arm']}|{c['size']}"][c["label"].split()[1]]["achieved_power"] = c["reject"]

    src = open(__file__).read()
    sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
    res = dict(
        note="SIMULATED DATA ONLY. No empirical content.",
        config=dict(reps=a.reps, null_reps=a.null_reps, seed=a.seed, jobs=a.jobs, alpha=pt.ALPHA,
                    dgp=pt.DGP_DEFAULTS, sizes=SIZES, grid=GRID, grid_sensitivity=GRID_SENS,
                    scenarios={k: dict(label=v[0], **v[1]) for k, v in SCENARIOS.items()},
                    sha256={p: sha(p) for p in ("pipeline_template.py", "power_sim.py", "power_v2.py")},
                    elapsed_s=round(time.time() - t0)),
        v1_reproduction=repro,
        analytic={k: analytic_tau(**v[1]) for k, v in SCENARIOS.items()}
        | {"v1": analytic_tau(0.0, 1.0, 0.05, 0.05)},
        mde=mde, cells=cells, mde_checks=checks, source_power_v2=src)
    with open(a.out, "w") as fh:
        json.dump(res, fh, indent=1, default=float)
    print(f"written {a.out}  {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
