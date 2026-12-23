import numpy as np, json, sys
from multiprocessing import Pool
from filt import run, summarize
def job(args):
    L, M, T, dt, seed, dx = args[:6]; G = args[6] if len(args) > 6 else 6.0
    o = run(L, M, T=T, dt=dt, sub=(1, 2, 4), seed=seed, nblk=60, dx=dx, G=G)
    kap = np.sqrt(0.2)
    est = {}; xf = {}
    for r in o:
        b = o[r]; pi = b[:, 0] - kap * b[:, 3]; D = 1 - 0.5 * b[:, 2] - b[:, 1]
        beta = np.cov(pi, D)[0, 1] / D.var(ddof=1)
        est[r] = pi - beta * D
        h = len(pi) // 2   # cross-fitted coefficient: each half uses the slope of the other half
        b1 = np.cov(pi[:h], D[:h])[0, 1] / D[:h].var(ddof=1); b2 = np.cov(pi[h:], D[h:])[0, 1] / D[h:].var(ddof=1)
        xf[r] = np.concatenate([pi[:h] - b2 * D[:h], pi[h:] - b1 * D[h:]])
    n = min(len(est[r]) for r in est)
    lin = 2 * est[1][:n] - est[2][:n]
    quad = (8 * est[1][:n] - 6 * est[2][:n] + est[4][:n]) / 3
    se = lambda y: float(y.std(ddof=1) / np.sqrt(len(y)))
    xq = (8 * xf[1][:n] - 6 * xf[2][:n] + xf[4][:n]) / 3
    return dict(L=L, M=M, dt=dt, T=T, dx=dx, G=G, xquad=float(xq.mean()), se_xquad=se(xq), P1=float(est[1].mean()), P2=float(est[2].mean()), P4=float(est[4].mean()),
                se1=se(est[1]), lin=float(lin.mean()), se_lin=se(lin), quad=float(quad.mean()), se_quad=se(quad),
                s1=summarize(o[1]), s2=summarize(o[2]), s4=summarize(o[4]))
if __name__ == '__main__':
    tag = sys.argv[1]
    jobs = json.loads(sys.argv[2])
    with Pool(4) as p:
        res = p.map(job, [tuple(j) for j in jobs], chunksize=1)
    json.dump(res, open('scanB_%s.json' % tag, 'w'), default=float)
    for r in res:
        print('G=%g xquad=%.5f(%.5f) ' % (r['G'], r['xquad'], r['se_xquad']) + 'M=%3d L=%.2f dt=%.2e dx=%.4f T=%d: P(dt)=%.5f P(2dt)=%.5f P(4dt)=%.5f | lin=%.5f(%.5f) quad=%.5f(%.5f) | V=%.4f varc=%.4f D=%.4f' % (
            r['M'], r['L'], r['dt'], r['dx'], r['T'], r['P1'], r['P2'], r['P4'], r['lin'], r['se_lin'], r['quad'], r['se_quad'],
            r['s1']['V'], r['s1']['varc'], r['s1']['D']), flush=True)
