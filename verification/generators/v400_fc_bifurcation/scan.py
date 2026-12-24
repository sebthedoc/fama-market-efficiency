"""Lattice-filter scan of the threshold-profile surplus against F_c(k/3).

Model and estimator: mu' = mu e^{-a h} + s xi, dQ = phi(mu-p) h + sqrt(h) zeta, p = E[mu|Q],
phi(e) = M sign(e)(|e|-L)_+, sigma_z = Sigma = 1, k = 0.1.  Steps h, 2h, 4h share one path,
Richardson (8 P(h) - 6 P(2h) + P(4h))/3; control variate Sigma - 2 a v - c^2 with cross-fitted slope.

usage: python3 scan.py TAG jobs.json [workers<=4]
jobs: list of {"a","M","L","T","seed", optional "dt","dx","G"}
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import ctypes, json, os, sys, time
import numpy as np
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
SIGMA = SZ = 1.0
KCOST = 0.1
KAPPA = np.sqrt(2 * KCOST)
XMAX = 45.0
dp = ctypes.POINTER(ctypes.c_double)
ptr = lambda x: x.ctypes.data_as(dp)

class Par(ctypes.Structure):
    _fields_ = [('n', ctypes.c_int), ('nsub', ctypes.c_int), ('rmax', ctypes.c_int), ('nblk', ctypes.c_int),
                ('nb', ctypes.c_long), ('per', ctypes.c_long), ('L', ctypes.c_double), ('M', ctypes.c_double),
                ('sz', ctypes.c_double), ('kappa', ctypes.c_double), ('dt', ctypes.c_double),
                ('decay', ctypes.c_double), ('s', ctypes.c_double), ('dx', ctypes.c_double), ('na', ctypes.c_int)]

class Win(ctypes.Structure):
    _fields_ = [('o', ctypes.c_int), ('lo', ctypes.c_int), ('hi', ctypes.c_int)]

def Fc(a, kp=KCOST / 3):
    """max over V of sqrt(1 - 2 a V) (1 - sqrt(2 kp / V)), by golden section."""
    f = lambda V: np.sqrt(max(SIGMA - 2 * a * V, 0.0)) * (1 - np.sqrt(2 * kp / V)) * SZ
    lo, hi = 2 * kp, SIGMA / (2 * a); g = (np.sqrt(5) - 1) / 2
    for _ in range(200):
        x1, x2 = hi - g * (hi - lo), lo + g * (hi - lo)
        if f(x1) < f(x2): lo = x1
        else: hi = x2
    return float(f(lo))

def kernel(a, h, dx, na):
    """Sampled Gaussian transition kernel, one normalised column per absolute lattice index."""
    decay = np.exp(-a * h); s = np.sqrt(SIGMA * (1 - decay ** 2) / (2 * a))
    hb = int(np.ceil(7 * s / dx)) + 3
    x = np.arange(-na, na + 1) * dx
    off = np.arange(-hb, hb + 1) * dx
    K = np.exp(-(off[None, :] + x[:, None] * (1 - decay)) ** 2 / (2 * s * s))
    K /= K.sum(axis=1, keepdims=True)
    return np.ascontiguousarray(K), hb

def run(a, M, L, T, seed, dt=2.5e-4, dx=0.0125, G=8.0, nblk=60, burn=None, sub=(1, 2, 4)):
    if not os.path.exists(os.path.join(HERE, 'winfilt.dylib')):
        raise RuntimeError('winfilt.dylib is missing; compile it in the directory of this program: cc -O3 -shared -fPIC -o winfilt.dylib winfilt.c -framework Accelerate (macOS only)')
    lib = ctypes.CDLL(os.path.join(HERE, 'winfilt.dylib'))
    burn = max(20.0, 3.0 / a) if burn is None else burn
    rng = np.random.default_rng(seed)
    nw = int(round(G / dx)); n = 2 * nw + 1; na = int(round(XMAX / dx))
    assert n <= 4096
    Ks, hbs = zip(*[kernel(a, r * dt, dx, na) for r in sub])
    assert max(hbs) < 500
    decay = np.exp(-a * dt); s = np.sqrt(SIGMA * (1 - decay ** 2) / (2 * a))
    V0 = SIGMA / (2 * a)
    grid = np.arange(-nw, nw + 1) * dx
    pis = []; wins = (Win * len(sub))()
    for q in range(len(sub)):
        pi = np.exp(-grid ** 2 / (2 * V0)); pis.append(np.ascontiguousarray(pi / pi.sum()))
        wins[q] = Win(0, 0, n)
    mu = ctypes.c_double(rng.normal(0, np.sqrt(V0)))
    rmax = max(sub); nst = int(round(T / (dt * rmax))); nb = int(round(burn / (dt * rmax)))
    per = (nst - nb) // nblk; nst = nb + per * nblk
    P = Par(n, len(sub), rmax, nblk, nb, per, L, M, SZ, KAPPA, dt, decay, s, dx, na)
    Karr = (dp * len(sub))(*[ptr(k) for k in Ks]); parr = (dp * len(sub))(*[ptr(p) for p in pis])
    subc = (ctypes.c_int * len(sub))(*sub); hbc = (ctypes.c_int * len(sub))(*hbs)
    mu0 = np.zeros(len(sub)); dB = np.zeros(len(sub))
    acc = np.zeros((len(sub), nblk, 6)); cnt = np.zeros((len(sub), nblk))
    chunk = 100000; cb = chunk // rmax; big = 0
    while big < nst:
        xi = rng.standard_normal(chunk); ze = rng.standard_normal(chunk)
        m = min(cb, nst - big)
        lib.advance(ctypes.byref(P), subc, hbc, Karr, parr, wins, ctypes.byref(mu), ptr(mu0), ptr(dB),
                    ctypes.c_long(big), ctypes.c_long(m), ptr(xi), ptr(ze), ptr(acc), ptr(cnt))
        big += m
    return {r: acc[q] / cnt[q][:, None] for q, r in enumerate(sub)}

def series(o, a):
    """Per-block control-variate-adjusted surplus for each step, with cross-fitted slope."""
    xf, raw, D = {}, {}, {}
    for r, b in o.items():
        b = np.asarray(b)
        pi = b[:, 0] - KAPPA * b[:, 3]; d = SIGMA - 2 * a * b[:, 2] - b[:, 1] / SZ ** 2
        h = len(pi) // 2
        slope = lambda u, v: np.cov(u, v)[0, 1] / v.var(ddof=1)
        b1, b2 = slope(pi[:h], d[:h]), slope(pi[h:], d[h:])
        xf[int(r)] = np.concatenate([pi[:h] - b2 * d[:h], pi[h:] - b1 * d[h:]]); raw[int(r)] = pi; D[int(r)] = d
    return xf, raw, D

def analyse(o, a):
    se = lambda y: float(y.std(ddof=1) / np.sqrt(len(y)))
    xf, raw, D = series(o, a)
    R = lambda d: (8 * d[1] - 6 * d[2] + d[4]) / 3
    res = {}
    for name, d in (('xf', xf), ('raw', raw), ('D', D)):
        for r in d: res['%s%d' % (name, r)] = float(d[r].mean()); res['se_%s%d' % (name, r)] = se(d[r])
        q = R(d); res['%s_ext' % name] = float(q.mean()); res['se_%s_ext' % name] = se(q)
    res['V'] = float(np.asarray(o[1])[:, 2].mean())
    return res

def job(j):
    t0 = time.time()
    o = run(**j)
    r = dict(j); r.update(analyse(o, j['a']))
    r.update(Fc=Fc(j['a']), secs=time.time() - t0, blocks={str(k): v.tolist() for k, v in o.items()})
    return r

def line(r):
    return ('a=%.3g M=%g L=%.3f seed=%d T=%g dt=%.2e | P(h)=%.5f(%.5f) ext=%.5f(%.5f) raw=%.5f(%.5f) Fc=%.5f | '
            'h-Fc=%+.5f ext-Fc=%+.5f | V=%.3f D=%+.4f(%.4f) | %.0fs') % (
        r['a'], r['M'], r['L'], r['seed'], r['T'], r.get('dt', 2.5e-4), r['xf1'], r['se_xf1'], r['xf_ext'], r['se_xf_ext'],
        r['raw_ext'], r['se_raw_ext'], r['Fc'], r['xf1'] - r['Fc'], r['xf_ext'] - r['Fc'], r['V'], r['D_ext'], r['se_D_ext'], r['secs'])

if __name__ == '__main__':
    tag = sys.argv[1]; jobs = json.load(open(sys.argv[2])); nw = min(int(sys.argv[3]) if len(sys.argv) > 3 else 4, 4)
    out = os.path.join(HERE, 'runs_%s.json' % tag)
    res = []
    with Pool(nw) as p:
        for r in p.imap_unordered(job, jobs, chunksize=1):
            res.append(r); print(line(r), flush=True)
            json.dump(res, open(out, 'w'))
