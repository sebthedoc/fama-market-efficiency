"""At each optimised (M, L): two fresh long paths, one path with halved finest step, and
domain / mesh / stiffness checks.  Writes runs_confirm.json."""
import json, os
from multiprocessing import Pool
import scan

opt = json.load(open(os.path.join(scan.HERE, 'optima.json')))
jobs = []
for i, o in enumerate(opt.values()):
    a, M, L = o['a'], o['M'], o['L']
    for s in (1, 2):
        jobs.append(dict(a=a, M=M, L=L, T=6000.0, seed=50000 + 10 * i + s, kind='confirm'))
    jobs.append(dict(a=a, M=M, L=L, T=4000.0, seed=60000 + i, dt=1.25e-4, kind='halfstep'))
    for f in (3.0, 9.0):   # much stiffer barriers on the screening path
        jobs.append(dict(a=a, M=round(f * M, 1), L=L, T=1200.0, seed=1000 + int(round(100 * a)), kind='stiff'))
for a in (0.03, 0.25):
    o = opt['%.2f' % a]
    base = dict(a=a, M=o['M'], L=o['L'], T=600.0, seed=70000 + int(100 * a))
    jobs += [dict(base, kind='base'), dict(base, G=12.0, kind='wide'), dict(base, dx=0.00625, kind='finemesh')]

def job(j):
    j = dict(j); kind = j.pop('kind'); r = scan.job(j); r['kind'] = kind; return r

if __name__ == '__main__':
    res = []
    with Pool(4) as p:
        for r in p.imap_unordered(job, jobs, chunksize=1):
            res.append(r); print(r['kind'], scan.line(r), flush=True)
            json.dump(res, open(os.path.join(scan.HERE, 'runs_confirm.json'), 'w'))
