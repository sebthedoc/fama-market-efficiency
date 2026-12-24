#!/usr/bin/env python3
"""Arm T power/size with the intersection-union comparison leg tau_M - tau_{N,bind}.
SIMULATED DATA ONLY. Estimator, gates and contrasts come from the unmodified
pipeline_template.py; the v1 generator of power_sim.py gains a common intensive-margin
effect c (all binding treated post stocks) next to the exit effect kappa (M only).
Every stock in the sample is binding-spread: M = 1/3, N_bind = 2/3 (nonbinding stocks
enter neither contrast)."""
import json, math, os, sys, time, hashlib
from multiprocessing import Pool
import numpy as np
import pipeline_template as pt
import power_sim as v1

SEED = 20261223
ALPHAS = (0.025, 0.0125)


def simulate(S, kappa, c, rng, shock=True, m_base=1.0, kn=None):
    """c: proportional variance rise common to M and N_bind; kappa: extra rise in M.
    m_base: M/N_bind ratio of pre-AND-post announcement variance (level difference).
    Draw order is that of power_sim.simulate_equity."""
    p = v1.ARM_T_DEFAULTS
    K = p["n_pre"] + p["n_post"]
    T = rng.permutation(S) < int(round(p["share_treated"] * S))
    M = rng.permutation(S) < int(round(p["share_marginal"] * S))
    sigma = np.exp(rng.normal(-3.0, 0.3, S))
    mult = np.exp(rng.normal(0, p["stock_var_sd"], S) - p["stock_var_sd"] ** 2 / 2)
    scale = sigma * np.exp(rng.normal(0, p["scale_err_sd"], S))
    st = np.repeat(np.arange(S), K)
    rel = np.tile(np.arange(-p["n_pre"], p["n_post"]), S)
    post = rel >= 0
    shocked = T[st] & post & shock
    hit = shocked & M[st]
    z = rng.standard_t(p["t_df"], st.size) / math.sqrt(p["t_df"] / (p["t_df"] - 2))
    factor = 1.0 + c * shocked + kappa * hit
    r = z * sigma[st] * np.sqrt(mult[st] * factor * np.where(M[st], m_base, 1.0))
    part = 3.0 - p["exit_drop"] * hit * (kappa > 0) + rng.normal(0, 0.4, st.size)
    hs = 0.010 * (1.0 + p["spread_jump"] * shocked) * np.exp(rng.normal(0, 0.3, st.size))
    return dict(y=r, q=np.zeros(st.size), f=None, scale=scale[st],
                treated=T[st].astype(np.int64), post=post.astype(np.int64),
                marginal=M[st].astype(np.int64), rel_period=rel, cl=st, n_cl=S,
                participation=part, half_spread=hs)


def one(S, kappa, c, rng, **kw):
    a = simulate(S, kappa, c, rng, **kw)
    cap = v1.ARM_T_DEFAULTS["loss_cap"]
    res = pt.analyze(a, arm="T", loss_cap=cap)
    e = res["estimates"]
    # all stocks are binding, so the pipeline's stratum N *is* N_bind
    m, n, d = e["tau_M"], e["tau_N"], e["tau_M_minus_N"]
    return (m["est"], m["se"], m["p_pos"], n["est"], d["est"], d["se"], d["p_pos"],
            all(res["gates"].values()), res["refute_bound"], res["baseline_loss"])


def run_cell(task):
    key, S, kappa, c, kw, reps, seed = task
    rng = np.random.default_rng(seed)
    X = np.array([one(S, kappa, c, rng, **kw) for _ in range(reps)], float)
    m, sem, pm, n, d, sed, pd, gate, ref, base = X.T
    gate, ref = gate.astype(bool), ref.astype(bool)
    out = dict(key=key, stocks=S, kappa=kappa, c=c, extra=kw, reps=reps,
               tau_M=m.mean(), tau_N=n.mean(), diff=d.mean(), sd_M=m.std(ddof=1),
               sd_diff=d.std(ddof=1), se_M=sem.mean(), se_diff=sed.mean(),
               corr=np.corrcoef(m, d)[0, 1], baseline=base.mean(), gates_pass=gate.mean())
    for al in ALPHAS:
        old, leg, new = pm < al, pd < al, np.maximum(pm, pd) < al
        conf = new & gate
        out[f"a{al}"] = dict(reject_M=old.mean(), reject_diff=leg.mean(), reject_iut=new.mean(),
                             confirmed_iut=conf.mean(), confirmed_v1=(old & gate).mean(),
                             refuted=(gate & ref & ~conf).mean())
    return {k: (float(v) if isinstance(v, np.floating) else v) for k, v in out.items()}


def crossing(cells, al, field, target):
    x = [r["kappa"] for r in cells]
    return v1.crossing(x, [r[f"a{al}"][field] for r in cells], target)


def main(out="armT_sim_raw.json", scale=1.0, jobs=4):
    PR, NR = int(4000 * scale), int(20000 * scale)
    sizes = [2400, 1800, 1200]
    kap = [0.0, 0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45, 0.50, 0.60]
    tasks = []
    for S in sizes:
        for c in (0.0, 0.2):
            tasks += [("power", S, k, c, {}, PR) for k in kap]
        for c in (0.0, 0.05, 0.10, 0.20, 0.30, 0.50, 1.00):
            tasks.append(("null_boundary", S, 0.0, c, {}, NR))
        tasks.append(("null_sharp", S, 0.0, 0.0, dict(shock=False), NR))
        # other face of the union null: tau_M = 0 while tau_N < 0
        tasks.append(("null_M_zero", S, 0.2, -0.2, {}, NR))
        # stress: M has a higher loss level, common PROPORTIONAL effect
        for mb in (1.1, 1.25):
            tasks.append(("stress_level", S, 0.0, 0.2, dict(m_base=mb), NR))
    seeds = np.random.SeedSequence(SEED).spawn(len(tasks))
    t0 = time.time()
    with Pool(jobs) as pool:
        cells = pool.map(run_cell, [t + (s,) for t, s in zip(tasks, seeds)], chunksize=1)
        mde, checks = [], []
        for S in sizes:
            for c in (0.0, 0.2):
                sub = [r for r in cells if r["key"] == "power" and r["stocks"] == S and r["c"] == c]
                for al in ALPHAS:
                    for rule, field in (("iut", "reject_iut"), ("v1", "reject_M"),
                                        ("confirmed", "confirmed_iut")):
                        for tg in (0.80, 0.90):
                            k = crossing(sub, al, field, tg)
                            row = dict(stocks=S, c=c, alpha=al, rule=rule, field=field, target=tg, mde=k)
                            if k is not None:
                                x = [r["kappa"] for r in sub]
                                row["tau_M"] = float(np.interp(k, x, [r["tau_M"] for r in sub]))
                                checks.append(("check", S, k, c, {}, PR))
                            mde.append(row)
        cs = np.random.SeedSequence(SEED + 1).spawn(len(checks))
        done = pool.map(run_cell, [t + (s,) for t, s in zip(checks, cs)], chunksize=1)
    it = iter(done)
    for row in mde:
        if row["mde"] is not None:
            row["achieved"] = next(it)[f"a{row['alpha']}"][row["field"]]
    sha = lambda f: hashlib.sha256(open(f, "rb").read()).hexdigest()
    json.dump(dict(simulated_only=True, seed=SEED, reps_power=PR, reps_null=NR,
                   dgp=v1.ARM_T_DEFAULTS, sha256={f: sha(f) for f in
                   ("pipeline_template.py", "power_sim.py", "armT_sim.py")},
                   cells=cells, mde=mde, elapsed_s=time.time() - t0),
              open(out, "w"), indent=1)
    print("done", time.time() - t0)


if __name__ == "__main__":
    main(*( [sys.argv[1], float(sys.argv[2])] if len(sys.argv) > 2 else []))
