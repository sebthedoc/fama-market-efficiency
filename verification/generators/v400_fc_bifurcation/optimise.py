"""Optimise (M, L) at each a on a common path per a (screening), by repeated quadratic fits of the
extrapolated surplus in (log M, log L).  Stores all runs in runs_screen.json and optima.json."""
import json, os, sys
import numpy as np
from multiprocessing import Pool
import scan

HERE = scan.HERE
AS = [0.03, 0.06, 0.10, 0.15, 0.20, 0.25]
T_SCREEN = 1200.0
SEED = lambda a: 1000 + int(round(100 * a))
L0 = lambda a: 1.15 * (0.25 / a) ** (1 / 3)

def fit(pts, centre, ridge_box):
    X = np.array([[1, x, y, x * x, x * y, y * y] for x, y, _ in pts]); z = np.array([p[2] for p in pts])
    w = np.exp(-np.array([((x - centre[0]) / 0.7) ** 2 + ((y - centre[1]) / 0.2) ** 2 for x, y, _ in pts]))
    c = np.linalg.lstsq(X * np.sqrt(w)[:, None], z * np.sqrt(w), rcond=None)[0]
    xs = np.linspace(centre[0] - ridge_box[0], centre[0] + ridge_box[0], 201)
    ys = np.linspace(centre[1] - ridge_box[1], centre[1] + ridge_box[1], 201)
    Xg, Yg = np.meshgrid(xs, ys)
    Z = c[0] + c[1] * Xg + c[2] * Yg + c[3] * Xg ** 2 + c[4] * Xg * Yg + c[5] * Yg ** 2
    i = np.unravel_index(Z.argmax(), Z.shape)
    return (float(Xg[i]), float(Yg[i])), float(Z[i])

def mk(a, x, y):
    return dict(a=a, M=round(float(np.exp(x)), 2), L=round(float(np.exp(y)), 3), T=T_SCREEN, seed=SEED(a))

if __name__ == '__main__':
    runs = []
    with Pool(4) as p:
        def go(jobs):
            seen = {(r['a'], r['M'], r['L']) for r in runs}
            jobs = [j for j in jobs if (j['a'], j['M'], j['L']) not in seen]
            for r in p.imap_unordered(scan.job, jobs, chunksize=1):
                runs.append(r); print(scan.line(r), flush=True)
                json.dump(runs, open(os.path.join(HERE, 'runs_screen.json'), 'w'))
        go([mk(a, np.log(M), np.log(f * L0(a))) for a in AS for M in (9, 18, 36) for f in (0.85, 1.0, 1.18)])
        for it in range(3):
            jobs = []
            for a in AS:
                pts = [(np.log(r['M']), np.log(r['L']), r['xf_ext']) for r in runs if r['a'] == a]
                best = max(pts, key=lambda q: q[2])
                (x, y), _ = fit(pts, best[:2], (0.7, 0.16))
                dx, dy = [(0.35, 0.10), (0.30, 0.07), (0.25, 0.06)][it]
                jobs += [mk(a, x, y), mk(a, x + dx, y), mk(a, x - dx, y), mk(a, x, y + dy), mk(a, x, y - dy)]
                print('round %d a=%.2f centre M=%.1f L=%.3f' % (it, a, np.exp(x), np.exp(y)), flush=True)
            go(jobs)
    opt = {}
    for a in AS:
        rs = [r for r in runs if r['a'] == a]
        pts = [(np.log(r['M']), np.log(r['L']), r['xf_ext']) for r in rs]
        b = max(rs, key=lambda r: r['xf_ext'])
        (x, y), z = fit(pts, (np.log(b['M']), np.log(b['L'])), (0.35, 0.08))
        opt['%.2f' % a] = dict(a=a, M=round(float(np.exp(x)), 2), L=round(float(np.exp(y)), 3), fit_value=z,
                               best_screen=dict(M=b['M'], L=b['L'], value=b['xf_ext']), n_screen=len(rs))
        print('OPT', opt['%.2f' % a], flush=True)
    json.dump(opt, open(os.path.join(HERE, 'optima.json'), 'w'), indent=1)
