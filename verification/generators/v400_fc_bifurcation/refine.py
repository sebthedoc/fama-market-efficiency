"""Step-size study around the sign change: five steps h..16h on one path, h = 6.25e-5.
(M, L) are interpolated (monotone cubic in a) from optima.json.  Writes runs_refine.json."""
import json, os
import numpy as np
from multiprocessing import Pool
from scipy.interpolate import PchipInterpolator
import scan

opt = list(json.load(open(os.path.join(scan.HERE, 'optima.json'))).values())
A = [o['a'] for o in opt]
logM = PchipInterpolator(A, np.log([o['M'] for o in opt]))
logL = PchipInterpolator(A, np.log([o['L'] for o in opt]))
jobs = [(a, s) for a, s in ((.13, 1), (.14, 1), (.15, 1), (.16, 1), (.17, 1), (.18, 1), (.15, 2), (.16, 2))]

def job(j):
    a, s = j
    M, L = round(float(np.exp(logM(a))), 2), round(float(np.exp(logL(a))), 3)
    seed = 80000 + int(round(1000 * a)) + 1000 * s
    o = scan.run(a, M, L, 3000.0, seed, dt=6.25e-5, sub=(1, 2, 4, 8, 16))
    return dict(a=a, M=M, L=L, T=3000.0, seed=seed, dt=6.25e-5, Fc=scan.Fc(a), blocks={str(k): v.tolist() for k, v in o.items()})

if __name__ == '__main__':
    res = []
    with Pool(4) as p:
        for r in p.imap_unordered(job, jobs, chunksize=1):
            res.append(r)
            xf = scan.series(r['blocks'], r['a'])[0]
            print('a=%.2f seed=%d' % (r['a'], r['seed']), ' '.join('%dh:%+.6f' % (k, xf[k].mean() - r['Fc']) for k in sorted(xf)), flush=True)
            json.dump(res, open(os.path.join(scan.HERE, 'runs_refine.json'), 'w'))
