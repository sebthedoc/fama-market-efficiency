#!/usr/bin/env python3
"""Arm-D verdict frequencies under alternative delta. SIMULATED DATA ONLY.

Replays a subset of the v2 power cells with the same seeds and draws, and applies
the registered decision rule with delta = frac * baseline for several frac.
Run from this directory. The programs are checked by SHA-256 against the results file.
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import hashlib, json, os, sys
from multiprocessing import Pool

sys.dont_write_bytecode = True
V2 = json.load(open(os.path.join("results", "power_v2_results.json")))

import numpy as np
import power_v2 as v2          # patches the arm-D generator
import pipeline_template as pt

FRACS = (0.10, 0.05, 0.025, 0.0)
SIZES = (3200, 12800)


def run(item):
    i, sc, task = item
    armkey, size, label, effect, over, reps, seed = task
    rng = np.random.default_rng(seed)
    cnt = {f: dict(CONFIRMED=0, REFUTED=0, INCONCLUSIVE=0, UNINFORMATIVE=0) for f in FRACS}
    for _ in range(reps):
        a = pt.simulate_event_contracts(size, effect, rng, **over)
        r = pt.analyze(a, arm="D", primary=armkey[2:])
        tm, L = r["estimates"]["tau_M"], r["estimates"]["tau_M_L"]["est"]
        # baseline of the model-free outcome: marginal, control, pre cell
        base_L = float(pt.loss(a)[(a["marginal"] == 1) & (a["treated"] == 0) & (a["post"] == 0)].mean())
        for f in FRACS:
            confirm, refute = r["primary_reject"], tm["hi"] < f * r["baseline_loss"]
            if not all(r["gates"].values()):
                v = "UNINFORMATIVE"
            elif (confirm and not L > 0) or (refute and not confirm and not L < f * base_L):
                v = "INCONCLUSIVE"
            elif confirm:
                v = "CONFIRMED"
            elif refute:
                v = "REFUTED"
            else:
                v = "INCONCLUSIVE"
            if f == pt.SESOI_FRAC:
                assert v == r["verdict"], (v, r["verdict"])
            cnt[f][v] += 1
    old = V2["cells"][i]
    diff = max(abs(cnt[0.10][k] / reps - old[k.lower()]) for k in cnt[0.10])
    return dict(scenario=sc, size=size, label=label, effect=effect, reps=reps,
                v2_max_abs_diff=diff,
                by_frac={str(f): {k: n / reps for k, n in c.items()} for f, c in cnt.items()})


if __name__ == "__main__":
    for p, h in V2["config"]["sha256"].items():
        path = p
        assert hashlib.sha256(open(path, "rb").read()).hexdigest() == h, p
    tasks = v2.build_tasks(2000, 4000)
    seeds = np.random.SeedSequence(20261223 + 100).spawn(len(tasks))
    pick = [(i, sc, t + [seeds[i]]) for i, (sc, t) in enumerate(tasks)
            if t[0] == "D-S" and t[1] in SIZES
            and sc in ("cap", "learn_same", "learn_half")
            and (t[3] in (0.0, 0.6, 0.8, 0.9, 1.0) and t[2] in ("H1 exit", "N1 standard benchmark")
                 or t[2].startswith(("N0", "NB")))]
    print(len(pick), "cells", flush=True)
    with Pool(4) as pool:
        out = pool.map(run, pick, chunksize=1)
    worst = max(c["v2_max_abs_diff"] for c in out)
    json.dump(dict(note="SIMULATED DATA ONLY", fracs=FRACS, v2_reproduction_max_abs_diff=worst,
                   cells=out), open("results/delta_sweep.json", "w"), indent=1)
    print("max abs diff against v2 at frac 0.10:", worst)
    for c in sorted(out, key=lambda c: (c["scenario"], c["size"], c["label"], c["effect"])):
        print(c["scenario"], c["size"], c["label"][:3], c["effect"] if not c["label"].startswith("NB") else round(c["effect"], 3),
              " | ".join(f'{v["CONFIRMED"]:.3f}/{v["REFUTED"]:.3f}/{v["INCONCLUSIVE"]:.3f}' for v in c["by_frac"].values()))
