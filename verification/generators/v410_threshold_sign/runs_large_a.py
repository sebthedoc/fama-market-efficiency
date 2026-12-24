"""Floating-point runs at larger a (k = 1/10, Sigma = sigma_z = 1): sign of the gap up to theta = a k = 1/2.
Uses the filter and estimator of scan.py.  Three worker processes, fixed seeds."""
import json, os, sys
from multiprocessing import Pool
import scan
GRID = {1.0: [(M, L) for M in (30, 50, 80) for L in (0.65, 0.72, 0.80)],
        2.5: [(M, L) for M in (40, 80) for L in (0.50, 0.56, 0.62)],
        5.0: [(M, L) for M in (40, 80) for L in (0.45, 0.48, 0.52)]}
if __name__ == '__main__':
    jobs = [dict(a=a, M=float(M), L=L, T=80.0, seed=910000 + int(10 * a), dx=0.00625, G=3.5, dt=1e-4, burn=10.0)
            for a in GRID for M, L in GRID[a]]
    res = []
    with Pool(3) as p:
        for r in p.imap_unordered(scan.job, jobs, chunksize=1):
            res.append(r); print(scan.line(r), flush=True)
    json.dump(res, open(os.path.join(scan.HERE, 'runs_large_a.json'), 'w'))
