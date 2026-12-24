"""Paired mesh check (same path) of the step levels used in refine.py, a = 0.16.  Writes runs_meshcheck.json."""
import json, os
from multiprocessing import Pool
import numpy as np
import scan

M, L = [(r['M'], r['L']) for r in json.load(open(os.path.join(scan.HERE, 'runs_refine.json'))) if r['a'] == 0.16][0]

def job(dx):
    o = scan.run(0.16, M, L, 400.0, 81160, dt=6.25e-5, dx=dx, sub=(1, 2, 4))
    K = {}
    for r in (1, 2, 4):
        h = r * 6.25e-5
        k, hb = scan.kernel(0.16, h, dx, 0)
        off = np.arange(-hb, hb + 1) * dx
        v = (k[0] * off ** 2).sum() - (k[0] * off).sum() ** 2
        K[r] = float(abs(v / ((1 - np.exp(-2 * 0.16 * h)) / 0.32) - 1))
    return dict(a=0.16, M=M, L=L, dx=dx, kernel_var_err=K, blocks={str(k): v.tolist() for k, v in o.items()})

if __name__ == '__main__':
    with Pool(2) as p:
        res = p.map(job, [0.0125, 0.00625])
    json.dump(res, open(os.path.join(scan.HERE, 'runs_meshcheck.json'), 'w'))
    for r in res: print('dx', r['dx'], 'kernel variance error', r['kernel_var_err'])
    for k in '124':
        d = [scan.series(r['blocks'], 0.16)[1][int(k)] for r in res]
        e = d[1] - d[0]
        print('step %sh: raw(dx=0.00625) - raw(dx=0.0125) = %+.3e (%.1e)' % (k, e.mean(), e.std(ddof=1) / len(e) ** .5))
