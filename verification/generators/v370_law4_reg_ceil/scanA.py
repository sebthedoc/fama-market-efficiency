import numpy as np, sys, json
from multiprocessing import Pool
from filt import run, summarize
def job(args):
    L, M, T, dt, seed = args
    o = run(L, M, T=T, dt=dt, sub=(1, 2), seed=seed, nblk=40)
    s1, s2 = summarize(o[1]), summarize(o[2])
    # paired Richardson on control-variate block estimates
    return dict(L=L, M=M, dt=dt, T=T, f=s1, c=s2, rich=2 * s1['Pi_cv'] - s2['Pi_cv'])
if __name__ == '__main__':
    jobs = []
    for M, dt in [(10, 1e-3), (20, 1e-3), (40, 5e-4), (80, 2.5e-4)]:
        for L in [0.9, 1.0, 1.1, 1.2, 1.3, 1.5]:
            jobs.append((L, M, 1500.0, dt, int(1000 * L + M)))
    with Pool(4) as p:
        res = p.map(job, jobs, chunksize=1)
    json.dump(res, open('scanA.json', 'w'), default=float)
    print('F_c(k/3)=0.5585')
    for r in res:
        print('M=%3d L=%.1f dt=%.1e  Pi_cv(dt)=%.4f(%.4f) Pi_cv(2dt)=%.4f  Rich=%.4f  V=%.3f varc=%.4f D=%.4f raw=%.3f' % (
            r['M'], r['L'], r['dt'], r['f']['Pi_cv'], r['f']['se_cv'], r['c']['Pi_cv'], r['rich'], r['f']['V'], r['f']['varc'], r['f']['D'], r['f']['raw']))
