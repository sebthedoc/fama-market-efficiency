#!/usr/bin/env python3
"""Rerun stored cells of the simulated power analysis from their seeds and require equality.
usage: reproduce.py D i j ...   (indices of cells in results/power_v2_results.json)
       reproduce.py T i j ...   (indices of cells in results/armT_power_v2.json)
       reproduce.py D list | T list"""
import sys, json, numpy as np
import power_v2 as v2, power_sim as ps, armT_sim as at
which, args = sys.argv[1], sys.argv[2:]
bad = 0
if which == 'D':
    R = json.load(open('results/power_v2_results.json')); C = R['cells']
    T = v2.build_tasks(R['config']['reps'], R['config']['null_reps'])
    S = np.random.SeedSequence(R['config']['seed'] + 100).spawn(len(T))
    if len(T) != len(C): raise SystemExit('cell count differs')
    if args == ['list']: [print(i, c['scenario'], c['arm'], c['size'], c['label'], c['effect'], c['reps']) for i, c in enumerate(C)]; raise SystemExit
    for i in map(int, args):
        r = ps.run_cell(tuple(T[i][1] + [S[i]])); c = C[i]
        w = max(abs(r[k] - c[k]) for k in ('tau_mean', 'tau_sd', 'baseline', 'reject', 'confirmed', 'refuted'))
        print('D', i, c['scenario'], c['arm'], c['size'], c['label'], c['effect'], 'max difference', w, flush=True); bad += w > 1e-12
else:
    R = json.load(open('results/armT_power_v2.json')); C = R['cells']; T = []
    PR, NR = 4000, 20000
    for s in (2400, 1800, 1200):
        for c in (0.0, 0.2): T += [('power', s, k, c, {}, PR) for k in (0.0, .10, .15, .20, .25, .30, .35, .40, .45, .50, .60)]
        T += [('null_boundary', s, 0.0, c, {}, NR) for c in (0.0, 0.05, 0.10, 0.20, 0.30, 0.50, 1.00)]
        T += [('null_sharp', s, 0.0, 0.0, dict(shock=False), NR), ('null_M_zero', s, 0.2, -0.2, {}, NR)]
        T += [('stress_level', s, 0.0, 0.2, dict(m_base=m), NR) for m in (1.1, 1.25)]
    if len(T) != len(C): raise SystemExit('cell count differs')
    S = np.random.SeedSequence(at.SEED).spawn(len(T))
    if args == ['list']: [print(i, *t) for i, t in enumerate(T)]; raise SystemExit
    for i in map(int, args):
        r = at.run_cell(T[i] + (S[i],)); c = C[i]
        w = max([abs(r[k] - c[k]) for k in ('tau_M', 'tau_N', 'sd_diff')] + [abs(r[a][k] - c[a][k]) for a in ('a0.025', 'a0.0125') for k in r[a]])
        print('T', i, *T[i], 'max difference', w, flush=True); bad += w > 1e-12
if bad: raise SystemExit('FAIL')
print('PASS')
