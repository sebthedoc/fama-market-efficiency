"""Tight bracket of the sign change: a = 0.16, 0.17, (M, L) interpolated from the six optima
(cubic in log a), two fresh seeds each.  Writes runs_bracket2.json."""
import json, os
import numpy as np
from multiprocessing import Pool
import scan

opt = json.load(open(os.path.join(scan.HERE, 'optima.json'))).values()
la = np.log([o['a'] for o in opt])
cM = np.polyfit(la, np.log([o['M'] for o in opt]), 3)
cL = np.polyfit(la, np.log([o['L'] for o in opt]), 3)
jobs = [dict(a=a, M=round(float(np.exp(np.polyval(cM, np.log(a)))), 2),
             L=round(float(np.exp(np.polyval(cL, np.log(a)))), 3), T=3000.0, seed=80000 + int(100 * a) * 10 + s)
        for a in (0.16, 0.17) for s in (1, 2)]

if __name__ == '__main__':
    res = []
    with Pool(4) as p:
        for r in p.imap_unordered(scan.job, jobs, chunksize=1):
            res.append(r); print(scan.line(r), flush=True)
            json.dump(res, open(os.path.join(scan.HERE, 'runs_bracket2.json'), 'w'))
