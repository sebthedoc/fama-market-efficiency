#!/usr/bin/env python3
"""
power_sim.py -- Monte Carlo power, minimum detectable effect and error rates of
the pre-registered Marginal-Exit Reversal test (prereg_empirical_test.tex).

EVERYTHING HERE IS SIMULATED. No market data are read, and no number printed by
this script is an empirical finding. The data-generating processes are design
assumptions; their parameters are listed in the output and in the pre-registration.

The estimator and the decision rule are imported from pipeline_template.py, so the
power reported here is the power of the exact code that will analyse real data.

Usage
-----
  python power_sim.py                 # full run (default 2000 replications per cell)
  python power_sim.py --quick         # 200 replications, smaller grid (smoke test)
  python power_sim.py --reps 5000 --jobs 8 --out power_results.json

Arm D  binary event contracts, disclosure shock, clusters = events. Run twice:
       D-S with the pre-registered calibration-assisted outcome S = q(1-q) and
       D-L with the model-free squared error L = (y-q)^2.
       Alternative indexed by pi = share of marginal-stratum events whose informed
       traders exit after the public forecast improves. pi = 0 is the standard
       benchmark in which better public information lowers pricing error.
Arm T  equity earnings announcements, tick/latency shock randomised across stocks,
       clusters = stocks. Alternative indexed by kappa = proportional rise in
       normalised announcement-return variance in the marginal stratum.

Nulls  N0 sharp null (nothing changes): size of the primary test.
       N1 standard benchmark (pi = 0 / kappa = 0 with the shock biting).
       N2 sharp null plus a common post-period noise shock (arm D).
       N3 parallel-trend violation (arm D): shows what the placebo gate is for.
       NX exit happens but private information was worthless (arm D): the
          decision rule should return REFUTED.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.stats import norm

import pipeline_template as pt

POWERS = (0.80, 0.90)
VERDICTS = ("CONFIRMED", "REFUTED", "INCONCLUSIVE", "UNINFORMATIVE")


# ----------------------------------------------------------------------------
# Arm T generator (arm D generator lives in pipeline_template.py)
# ----------------------------------------------------------------------------
ARM_T_DEFAULTS = dict(n_pre=8, n_post=7, share_treated=0.5, share_marginal=1 / 3,
                      t_df=5, stock_var_sd=0.4, scale_err_sd=0.10, spread_jump=0.5,
                      exit_drop=0.3, shock=True, loss_cap=25.0)


def simulate_equity(n_stocks, kappa, rng, **over):
    """Synthetic earnings-announcement panel for a randomised tick/latency shock.

    r = sigma_i * sqrt(m_i * (1 + kappa * hit)) * t_5 (unit variance), where hit marks
    marginal treated stocks after the shock and m_i is a persistent stock multiplier.
    Loss = (r / scale_i)^2 with scale_i a noisy pre-period estimate of sigma_i.
    """
    p = {**ARM_T_DEFAULTS, **over}
    S, K = int(n_stocks), p["n_pre"] + p["n_post"]
    T = rng.permutation(S) < int(round(p["share_treated"] * S))
    M = rng.permutation(S) < int(round(p["share_marginal"] * S))
    sigma = np.exp(rng.normal(-3.0, 0.3, S))
    mult = np.exp(rng.normal(0, p["stock_var_sd"], S) - p["stock_var_sd"] ** 2 / 2)
    scale = sigma * np.exp(rng.normal(0, p["scale_err_sd"], S))
    st = np.repeat(np.arange(S), K)
    rel = np.tile(np.arange(-p["n_pre"], p["n_post"]), S)
    post = rel >= 0
    shocked = T[st] & post & bool(p["shock"])
    hit = shocked & M[st]
    z = rng.standard_t(p["t_df"], st.size) / math.sqrt(p["t_df"] / (p["t_df"] - 2))
    r = z * sigma[st] * np.sqrt(mult[st] * (1.0 + kappa * hit))
    part = 3.0 - p["exit_drop"] * hit * (kappa > 0) + rng.normal(0, 0.4, st.size)
    hs = 0.010 * (1.0 + p["spread_jump"] * shocked) * np.exp(rng.normal(0, 0.3, st.size))
    return dict(y=r, q=np.zeros(st.size), f=None, scale=scale[st],
                treated=T[st].astype(np.int64), post=post.astype(np.int64),
                marginal=M[st].astype(np.int64), rel_period=rel, cl=st, n_cl=S,
                participation=part, half_spread=hs)


# ----------------------------------------------------------------------------
# One Monte Carlo cell
# ----------------------------------------------------------------------------
def run_cell(task):
    armkey, size, label, effect, over, reps, seed = task
    arm, primary = armkey[0], (armkey[2:] or None)
    rng = np.random.default_rng(seed)
    est = np.empty(reps); se = np.empty(reps); rej = np.zeros(reps, bool)
    fs = np.zeros(reps, bool); plc = np.zeros(reps, bool); ex = np.zeros(reps, bool)
    base = np.empty(reps); verdict = np.zeros(len(VERDICTS)); subs = {}
    cap = None
    for r in range(reps):
        if arm == "D":
            a = pt.simulate_event_contracts(size, effect, rng, **over)
        else:
            a = simulate_equity(size, effect, rng, **over)
            cap = ARM_T_DEFAULTS["loss_cap"]
        res = pt.analyze(a, arm=arm, loss_cap=cap, primary=primary)
        tm = res["estimates"]["tau_M"]
        est[r], se[r], rej[r] = tm["est"], tm["se"], res["primary_reject"]
        fs[r], plc[r] = res["gates"]["G0a_first_stage"], res["gates"]["G0b_placebo"]
        ex[r] = res["estimates"]["exit_M"]["p_neg"] < pt.ALPHA
        base[r] = res["baseline_loss"]
        verdict[VERDICTS.index(res["verdict"])] += 1
        if res["verdict"] == "REFUTED":
            key = res["sub"][:3]
            subs[key] = subs.get(key, 0) + 1
    return dict(arm=armkey, size=size, label=label, effect=effect, reps=reps,
                tau_mean=float(est.mean()), tau_sd=float(est.std(ddof=1)),
                se_mean=float(se.mean()), baseline=float(base.mean()),
                reject=float(rej.mean()), first_stage=float(fs.mean()),
                placebo_pass=float(plc.mean()), exit_detected=float(ex.mean()),
                **{v.lower(): float(verdict[i] / reps) for i, v in enumerate(VERDICTS)},
                refuted_sub={k: v / reps for k, v in sorted(subs.items())})


# ----------------------------------------------------------------------------
# MDE by interpolation of the simulated power curve
# ----------------------------------------------------------------------------
def crossing(x, pw, target):
    """Smallest x at which the (monotonised) power curve reaches target; None if never."""
    pw = np.maximum.accumulate(np.asarray(pw, float))
    x = np.asarray(x, float)
    if pw[0] >= target:
        return float(x[0])
    for i in range(1, len(x)):
        if pw[i] >= target:
            return float(x[i - 1] + (target - pw[i - 1]) / (pw[i] - pw[i - 1]) * (x[i] - x[i - 1]))
    return None


def mde_block(rows, alpha):
    """rows: alternative cells of one (arm, size), sorted by effect, including effect 0."""
    x = [r["effect"] for r in rows]
    pw = [r["reject"] for r in rows]
    tau = [r["tau_mean"] for r in rows]
    slope, icpt = np.polyfit(x, tau, 1)
    out = {}
    for target in POWERS:
        xs = crossing(x, pw, target)
        out[f"{int(target * 100)}"] = dict(
            effect=xs, tau=None if xs is None else float(icpt + slope * xs),
            tau_analytic=float((norm.ppf(1 - alpha) + norm.ppf(target))
                               * np.interp(xs if xs is not None else x[-1], x,
                                           [r["tau_sd"] for r in rows])))
    out["tau_at_zero"] = float(icpt)
    out["tau_slope"] = float(slope)
    out["break_even_effect"] = float(-icpt / slope) if slope > 0 else None
    return out


def fnum(v, spec):
    if v is not None:
        return format(v, spec)
    width = int("".join(ch for ch in spec.split(".")[0] if ch.isdigit()) or 0)
    return "n/a".rjust(width)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--reps", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=20261223)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--out", default="power_results.json")
    args = ap.parse_args(argv)

    reps = 200 if args.quick else args.reps
    sizes_D = [800, 1600] if args.quick else [800, 1600, 3200, 6400]
    sizes_T = [1200] if args.quick else [1200, 2400]
    grid_D = [0.0, 0.3, 0.5, 0.7, 1.0] if args.quick else \
        [0.0, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 1.0]
    grid_T = [0.0, 0.2, 0.4] if args.quick else [0.0, 0.05, 0.10, 0.15, 0.20, 0.30, 0.40]

    nulls_D = [
        ("N0 sharp null", 0.0, dict(shock=False)),
        ("N2 sharp null + common post noise", 0.0, dict(shock=False, post_noise=0.05)),
        ("N3 trend violation (design failure)", 0.0, dict(trend_viol=0.03)),
        ("NX exit, worthless private info", 1.0,
         dict(v_pub=0.50, v_priv=0.02, v_res=0.48, d_priv=0.0, d_res=0.10)),
    ]
    nulls_T = [("N0 sharp null", 0.0, dict(shock=False))]

    tasks = []
    for G in sizes_D:
        for pi in grid_D:
            for ak in ("D-S", "D-L"):
                tasks.append([ak, G, "N1 standard benchmark" if pi == 0 else "H1 exit", pi, {}])
        for lab, eff, over in nulls_D:
            for ak in ("D-S", "D-L"):
                tasks.append([ak, G, lab, eff, over])
    for S in sizes_T:
        for k in grid_T:
            tasks.append(["T", S, "N1 no effect, shock bites" if k == 0 else "H1 exit", k, {}])
        for lab, eff, over in nulls_T:
            tasks.append(["T", S, lab, eff, over])
    seeds = np.random.SeedSequence(args.seed).spawn(len(tasks))
    tasks = [tuple(t) + (reps, s) for t, s in zip(tasks, seeds)]

    t0 = time.time()
    with Pool(args.jobs) as pool:
        cells = pool.map(run_cell, tasks, chunksize=1)
    alpha = pt.ALPHA

    print("=" * 100)
    print("MONTE CARLO POWER ANALYSIS -- SIMULATED DATA ONLY, NO EMPIRICAL CONTENT")
    print(f"replications per cell {reps}   seed {args.seed}   one-sided alpha {alpha}   "
          f"SESOI {pt.SESOI_FRAC:.2f} x baseline loss")
    print(f"Monte Carlo s.e. of a rate near 0.80: {math.sqrt(0.8 * 0.2 / reps):.4f}; "
          f"near 0.025: {math.sqrt(0.025 * 0.975 / reps):.4f}")
    print("arm D generator:", json.dumps({k: (round(v, 4) if isinstance(v, float) else v)
                                          for k, v in pt.DGP_DEFAULTS.items()}))
    print("arm T generator:", json.dumps({k: (round(v, 4) if isinstance(v, float) else v)
                                          for k, v in ARM_T_DEFAULTS.items()}))
    print("=" * 100)

    hdr = (f"{'scenario':<38}{'effect':>7}{'tau':>10}{'sd(tau)':>9}{'mean se':>9}{'reject':>8}"
           f"{'CONF':>7}{'REFUT':>7}{'INCON':>7}{'UNINF':>7}{'1st st':>7}{'plcbo':>7}{'exit':>6}")
    summary = {"config": dict(reps=reps, seed=args.seed, alpha=alpha, quick=args.quick,
                              arm_D=pt.DGP_DEFAULTS, arm_T=ARM_T_DEFAULTS),
               "cells": cells, "mde": {}}
    mde_rows, confirm_tasks = [], []
    for arm, sizes, unit, eff_name in (("D-S", sizes_D, "events", "pi"), ("D-L", sizes_D, "events", "pi"),
                                       ("T", sizes_T, "stocks", "kappa")):
        for size in sizes:
            sub = [c for c in cells if c["arm"] == arm and c["size"] == size]
            print(f"\nARM {arm}   {size} {unit}   (effect = {eff_name};  mean baseline of primary outcome "
                  f"{np.mean([c['baseline'] for c in sub]):.5f})")
            print(hdr)
            for c in sub:
                print(f"{c['label']:<38}{c['effect']:>7.2f}{c['tau_mean']:>+10.5f}{c['tau_sd']:>9.5f}"
                      f"{c['se_mean']:>9.5f}{c['reject']:>8.4f}{c['confirmed']:>7.3f}{c['refuted']:>7.3f}"
                      f"{c['inconclusive']:>7.3f}{c['uninformative']:>7.3f}{c['first_stage']:>7.3f}"
                      f"{c['placebo_pass']:>7.3f}{c['exit_detected']:>6.2f}")
            alt = sorted([c for c in sub if c["label"].startswith(("H1", "N1"))],
                         key=lambda c: c["effect"])
            m = mde_block(alt, alpha)
            summary["mde"][f"{arm}_{size}"] = m
            mde_rows.append((arm, size, unit, eff_name, m))
            for target in POWERS:
                e = m[f"{int(target * 100)}"]["effect"]
                if e is not None:
                    confirm_tasks.append((arm, size, f"check {int(target * 100)}", e, {}, reps))
    # fresh, independent replications at each interpolated MDE
    cseeds = np.random.SeedSequence(args.seed + 1).spawn(len(confirm_tasks))
    with Pool(args.jobs) as pool:
        checks = pool.map(run_cell, [t + (s,) for t, s in zip(confirm_tasks, cseeds)], chunksize=1)
    chk = {(c["arm"], c["size"], c["label"]): c for c in checks}
    summary["mde_checks"] = checks

    print("\n" + "=" * 100)
    print("MINIMUM DETECTABLE EFFECT (simulated power curve, linear interpolation on the effect grid)")
    print("tau = effect on mean loss in the marginal stratum; 'achieved' = power in fresh replications")
    print("at the interpolated MDE; 'analytic' = (z_{1-alpha} + z_{power}) * sd(tau_hat).")
    print(f"{'arm':<5}{'size':>6} {'unit':<7}{'tau(0)':>10}{'break-even':>11}"
          f"{'MDE80 eff':>10}{'MDE80 tau':>11}{'analytic':>10}{'achieved':>9}"
          f"{'MDE90 eff':>10}{'MDE90 tau':>11}{'analytic':>10}{'achieved':>9}")
    for arm, size, unit, eff_name, m in mde_rows:
        line = f"{arm:<5}{size:>6} {unit:<7}{m['tau_at_zero']:>+10.5f}{fnum(m['break_even_effect'], '>11.3f')}"
        for target in ("80", "90"):
            d = m[target]
            c = chk.get((arm, size, f"check {target}"))
            d["achieved_power"] = None if c is None else c["reject"]
            line += (f"{fnum(d['effect'], '>10.3f')}{fnum(d['tau'], '>+11.5f')}"
                     f"{d['tau_analytic']:>10.5f}{fnum(d['achieved_power'], '>9.3f')}")
        print(line)
    print("n/a: the target power is not reached anywhere on the effect grid at this sample size.")
    print("'MDE tau' is the value of tau_M at the MDE, measured from zero (the test is of tau_M > 0).")

    print("\nERROR RATES OF THE PRIMARY TEST AND OF THE DECISION RULE")
    print(f"{'arm':<5}{'size':>6}  {'scenario':<38}{'primary rejects':>16}{'verdict CONFIRMED':>19}"
          f"{'verdict REFUTED':>17}")
    for c in cells:
        if c["label"].startswith("N"):
            print(f"{c['arm']:<5}{c['size']:>6}  {c['label']:<38}{c['reject']:>16.4f}"
                  f"{c['confirmed']:>19.4f}{c['refuted']:>17.4f}")
    print("False refutation of a true theory (verdict REFUTED under H1):")
    for c in cells:
        if c["label"].startswith("H1"):
            print(f"{c['arm']:<5}{c['size']:>6}  effect {c['effect']:.2f}  tau {c['tau_mean']:+.5f}  "
                  f"REFUTED {c['refuted']:.4f}  {c['refuted_sub']}")

    with open(args.out, "w") as fh:
        json.dump(summary, fh, indent=1, default=lambda o: o.tolist() if hasattr(o, "tolist") else float(o))
    print(f"\nresults written to {args.out}")
    print(f"elapsed {time.time() - t0:.0f} s", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
