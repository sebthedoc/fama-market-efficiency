"""Spatial-mesh and domain-truncation study of the threshold-profile surplus against F_c(k/3).

Model (discrete time, step h): mu' = mu e^{-a h} + s xi,  dQ = phi(mu - p) h + sz sqrt(h) zeta,
p = E[mu | Q] by exact Bayes on a lattice of mesh dx on [-G, G], phi(e) = M sign(e)(|e| - L)_+.
Three steps h, 2h, 4h share one path; Richardson (8 P(h) - 6 P(2h) + P(4h))/3.
Estimator: c_t - kappa int |phi| rho_t, control variate D = Sigma - 2 a v_t - c_t^2/sz^2
with a cross-fitted slope (each half of the blocks uses the slope fitted on the other half).

The random stream reproduces the stored reference run (same seed, same draw order), so the
configuration (dx=0.025, G=6, seed 11) must return the stored value 0.55950.

usage: python3 mesh_study.py TAG '[[L,M,T,dt,seed,dx,G], ...]' [workers<=4]
"""
import ctypes, json, os, sys, time
import numpy as np
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
A, SIGMA, SZ, KCOST = 0.25, 1.0, 1.0, 0.1
KAPPA = np.sqrt(2 * KCOST)

class Par(ctypes.Structure):
    _fields_ = [('n', ctypes.c_int), ('nsub', ctypes.c_int), ('rmax', ctypes.c_int), ('nblk', ctypes.c_int),
                ('nb', ctypes.c_long), ('per', ctypes.c_long), ('L', ctypes.c_double), ('M', ctypes.c_double),
                ('sz', ctypes.c_double), ('kappa', ctypes.c_double), ('dt', ctypes.c_double),
                ('decay', ctypes.c_double), ('s', ctypes.c_double)]

def Fc(kp, a=A, Sigma=SIGMA, sz=SZ):
    """max over V of Phi_{k'}(V) = sz sqrt(Sigma - 2 a V) (1 - sqrt(2 k'/V))."""
    V = np.linspace(2 * kp * 1.0001, Sigma / (2 * a), 2000001)
    f = sz * np.sqrt(np.maximum(Sigma - 2 * a * V, 0)) * (1 - np.sqrt(2 * kp / V))
    return float(f.max())

def band_kernel(grid, a, Sigma, h):
    """Column-normalised sampled Gaussian transition kernel, as in the reference program."""
    n = grid.size; dx = grid[1] - grid[0]
    decay = np.exp(-a * h); s = np.sqrt(Sigma * (1 - decay ** 2) / (2 * a))
    hb = int(np.ceil(7 * s / dx)) + 3
    j = np.arange(n); Kb = np.zeros((n, 2 * hb + 1))
    for off in range(-hb, hb + 1):
        i = j + off; ok = (i >= 0) & (i < n)
        Kb[j[ok], off + hb] = np.exp(-(grid[i[ok]] - grid[j[ok]] * decay) ** 2 / (2 * s * s))
    Kb /= Kb.sum(axis=1, keepdims=True)
    # moment diagnostics of the lattice kernel at interior columns
    mid = slice(n // 4, 3 * n // 4); offs = np.arange(-hb, hb + 1) * dx
    m1 = (Kb[mid] * offs).sum(1); tgt = grid[mid] * (decay - 1)
    v2 = (Kb[mid] * offs ** 2).sum(1) - m1 ** 2
    return Kb, hb, decay, s, float(np.abs(v2 / s ** 2 - 1).max()), float(np.abs(m1 - tgt).max() / s)

def run(L, M, T, dt, seed, dx, G, sub=(1, 2, 4), nblk=60, burn=20.0):
    if not os.path.exists(os.path.join(HERE, 'latfilt.dylib')):
        raise RuntimeError('latfilt.dylib is missing; compile it in the directory of this program: cc -O3 -shared -fPIC -o latfilt.dylib latfilt.c')
    lib = ctypes.CDLL(os.path.join(HERE, 'latfilt.dylib'))
    rng = np.random.default_rng(seed)
    grid = np.arange(-G, G + dx / 2, dx); n = grid.size
    Ks, hbs, diag = [], [], {}
    for r in sub:
        Kb, hb, _, _, dv, dm = band_kernel(grid, A, SIGMA, r * dt)
        Ks.append(np.ascontiguousarray(Kb)); hbs.append(hb); diag[r] = (dv, dm)
    decay = np.exp(-A * dt); s = np.sqrt(SIGMA * (1 - decay ** 2) / (2 * A))
    pis = []
    for r in sub:
        pi = np.exp(-grid ** 2 / (2 * 0.6)); pis.append(np.ascontiguousarray(pi / pi.sum()))
    mu = ctypes.c_double(rng.normal(0, np.sqrt(0.6)))
    rmax = max(sub); nst = int(round(T / (dt * rmax))); nb = int(round(burn / (dt * rmax)))
    per = max((nst - nb) // nblk, 1)
    P = Par(n, len(sub), rmax, nblk, nb, per, L, M, SZ, KAPPA, dt, decay, s)
    dp = ctypes.POINTER(ctypes.c_double)
    ptr = lambda x: x.ctypes.data_as(dp)
    Karr = (dp * len(sub))(*[ptr(k) for k in Ks]); parr = (dp * len(sub))(*[ptr(p) for p in pis])
    subc = (ctypes.c_int * len(sub))(*sub); hbc = (ctypes.c_int * len(sub))(*hbs)
    mu0 = np.zeros(len(sub)); dB = np.zeros(len(sub))
    acc = np.zeros((len(sub), nblk, 6)); cnt = np.zeros((len(sub), nblk)); work = np.zeros(2 * n)
    chunk = 100000; cb = chunk // rmax; big = 0
    while big < nst:
        xi = rng.standard_normal(chunk); ze = rng.standard_normal(chunk)
        m = min(cb, nst - big)
        lib.advance(ctypes.byref(P), subc, hbc, Karr, ptr(grid), parr, ctypes.byref(mu), ptr(mu0), ptr(dB),
                    ctypes.c_long(big), ctypes.c_long(m), ptr(xi), ptr(ze), ptr(acc), ptr(cnt), ptr(work))
        big += m
    out = {}
    for q, r in enumerate(sub):
        good = cnt[q] > 0
        out[r] = acc[q][good] / cnt[q][good][:, None]
    return out, diag

def analyse(o):
    se = lambda y: float(y.std(ddof=1) / np.sqrt(len(y)))
    raw, cv, xf, Dm, V, res = {}, {}, {}, {}, {}, {}
    for r, b in o.items():
        pi = b[:, 0] - KAPPA * b[:, 3]; D = SIGMA - 2 * A * b[:, 2] - b[:, 1] / SZ ** 2
        beta = np.cov(pi, D)[0, 1] / D.var(ddof=1)
        h = len(pi) // 2
        b1 = np.cov(pi[:h], D[:h])[0, 1] / D[:h].var(ddof=1); b2 = np.cov(pi[h:], D[h:])[0, 1] / D[h:].var(ddof=1)
        raw[r] = pi; cv[r] = pi - beta * D; xf[r] = np.concatenate([pi[:h] - b2 * D[:h], pi[h:] - b1 * D[h:]])
        Dm[r] = D; V[r] = float(b[:, 2].mean())
        res['beta%d' % r] = float(beta)
    n = min(len(x) for x in raw.values())
    R = lambda d: (8 * d[1][:n] - 6 * d[2][:n] + d[4][:n]) / 3
    for name, d in (('raw', raw), ('cv', cv), ('xf', xf), ('D', Dm)):
        for r in d: res['%s%d' % (name, r)] = float(d[r].mean()); res['se_%s%d' % (name, r)] = se(d[r])
        q = R(d); res['%s_quad' % name] = float(q.mean()); res['se_%s_quad' % name] = se(q)
        l = 2 * d[1][:n] - d[2][:n]; res['%s_lin' % name] = float(l.mean()); res['se_%s_lin' % name] = se(l)
    res['V1'] = V[1]; res['nblk'] = int(n)
    return res

def job(args):
    L, M, T, dt, seed, dx, G = args
    t0 = time.time()
    o, diag = run(L, M, T, dt, int(seed), dx, G)
    res = analyse(o)
    res.update(L=L, M=M, T=T, dt=dt, seed=int(seed), dx=dx, G=G, secs=time.time() - t0,
               kern_var_err={str(r): diag[r][0] for r in diag}, kern_mean_err={str(r): diag[r][1] for r in diag},
               blocks={str(r): o[r].tolist() for r in o})
    return res

def line(r, fc):
    return ('M=%g L=%.2f dx=%.5f G=%g dt=%.3e seed=%d T=%g | P(h)=%.5f P(2h)=%.5f P(4h)=%.5f | quad cv=%.5f(%.5f) '
            'xfit=%.5f(%.5f) raw=%.5f(%.5f) | xfit-Fc=%+.5f | D(h)=%+.5f(%.5f) D(2h)=%+.5f D(4h)=%+.5f | '
            'kernel var err(h)=%.1e | V=%.4f | %.0fs') % (
        r['M'], r['L'], r['dx'], r['G'], r['dt'], r['seed'], r['T'], r['cv1'], r['cv2'], r['cv4'],
        r['cv_quad'], r['se_cv_quad'], r['xf_quad'], r['se_xf_quad'], r['raw_quad'], r['se_raw_quad'],
        r['xf_quad'] - fc, r['D1'], r['se_D1'], r['D2'], r['D4'], r['kern_var_err']['1'], r['V1'], r['secs'])

if __name__ == '__main__':
    tag = sys.argv[1]; jobs = json.loads(sys.argv[2]); nw = min(int(sys.argv[3]) if len(sys.argv) > 3 else 4, 4)
    fc = Fc(KCOST / 3)
    print('F_c(k/3) = %.5f' % fc, flush=True)
    with Pool(nw) as p:
        res = []
        for r in p.imap(job, [tuple(j) for j in jobs], chunksize=1):
            res.append(r); print(line(r, fc), flush=True)
            json.dump(dict(Fc=fc, runs=res), open(os.path.join(HERE, 'mesh_%s.json' % tag), 'w'))
