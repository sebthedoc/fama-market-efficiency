"""Driver for memfilt.c: exact Bayes lattice filter for a memoryless rule x = phi(e).

Benchmark primitives: a = 1/4, Sigma = 1, sigma_z = 1, k = 1/10 (kappa = sqrt(2k)).
"""
import ctypes, os, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
A, SIGMA, SZ, KCOST = 0.25, 1.0, 1.0, 0.1
KAPPA = float(np.sqrt(2 * KCOST))
C0 = SZ * np.sqrt(SIGMA)
V0 = SIGMA / (2 * A)
NS = 18
COLS = ['c', 'c2', 'v', 'R', 'R2', 'w', 'xhat2', 'x2', 'xs2', 'ind', 'e2', 'cR', 'G', 'cG', 'P', 'c2P', 'EG', 'cnt']


def build():
    lib = os.path.join(HERE, 'memfilt.dylib')
    src = os.path.join(HERE, 'memfilt.c')
    if not os.path.exists(lib) or os.path.getmtime(lib) < os.path.getmtime(src):
        subprocess.check_call(['cc', '-O3', '-march=native', '-shared', '-fPIC', '-o', lib, src])
    return lib


def band_kernel(grid, h):
    n = grid.size; dx = grid[1] - grid[0]
    decay = np.exp(-A * h); s = np.sqrt(SIGMA * (1 - decay ** 2) / (2 * A))
    hb = int(np.ceil(7 * s / dx)) + 3
    j = np.arange(n); Kb = np.zeros((n, 2 * hb + 1))
    for off in range(-hb, hb + 1):
        i = j + off; ok = (i >= 0) & (i < n)
        Kb[j[ok], off + hb] = np.exp(-(grid[i[ok]] - grid[j[ok]] * decay) ** 2 / (2 * s * s))
    Kb /= Kb.sum(axis=1, keepdims=True)
    return np.ascontiguousarray(Kb), hb, decay, s


def run(phi, T, h, seed, dx=0.01, G=6.0, nblk=40, burn=30.0, stride=0, tol=1e-16, nbin=0, ehmax=1.5):
    """phi: vectorised function of |e| >= 0 returning the order rate for e >= 0 (odd extension)."""
    lib = ctypes.CDLL(build())
    rng = np.random.default_rng(seed)
    grid = np.arange(-G, G + dx / 2, dx); n = grid.size
    Kb, hb, decay, s = band_kernel(grid, h)
    de = dx / 8; nt = int(2 * G / de) + 2
    tab = np.ascontiguousarray(phi(np.arange(nt) * de).astype(float))
    pi = np.exp(-grid ** 2 / (2 * 0.3)); pi /= pi.sum()
    win = (ctypes.c_int * 2)(0, n - 1)
    mu = ctypes.c_double(rng.normal() * np.sqrt(0.3))
    nburn = int(round(burn / h)); nmain = int(round(T / h)); per = nmain // nblk; nmain = per * nblk
    acc = np.zeros((nblk, NS)); work = np.zeros(2 * n)
    ne = (nmain // stride + 2) if stride else 1
    epath = np.zeros(ne)
    P = ctypes.POINTER(ctypes.c_double)
    f = lib.advance
    f.restype = None
    hist = np.zeros((max(nbin, 1), 6))
    def call(m, burn_all, acc_row, ep):
        xi = rng.standard_normal(m); ze = rng.standard_normal(m)
        f(ctypes.c_int(n), ctypes.c_int(hb), Kb.ctypes.data_as(P), grid.ctypes.data_as(P),
          tab.ctypes.data_as(P), ctypes.c_int(nt), ctypes.c_double(de),
          ctypes.c_double(SZ), ctypes.c_double(KAPPA), ctypes.c_double(h), ctypes.c_double(decay), ctypes.c_double(s),
          pi.ctypes.data_as(P), win, ctypes.byref(mu),
          ctypes.c_long(m), ctypes.c_long(m if burn_all else 0), ctypes.c_long(m + 1), ctypes.c_int(1),
          xi.ctypes.data_as(P), ze.ctypes.data_as(P),
          acc_row.ctypes.data_as(P), ctypes.c_long(stride), ep.ctypes.data_as(P), work.ctypes.data_as(P),
          ctypes.c_double(tol), hist.ctypes.data_as(P), ctypes.c_int(nbin), ctypes.c_double(ehmax))
    dummy = np.zeros(NS); ep0 = np.zeros(1)
    left = nburn
    while left > 0:
        m = min(left, 1_000_000); call(m, True, dummy, ep0); left -= m
    if stride:
        per -= per % stride; nmain = per * nblk
    eoff = 0
    for b in range(nblk):
        row = np.zeros(NS)
        ep = np.zeros(per // stride + 2) if stride else ep0
        call(per, False, row, ep)
        acc[b] = row
        if stride:
            kk = per // stride
            epath[eoff:eoff + kk] = ep[:kk]; eoff += kk
    cnt = acc[:, -1:]
    blk = acc / cnt
    mean = blk.mean(0); se = blk.std(0, ddof=1) / np.sqrt(nblk)
    out = {c: float(mean[i]) for i, c in enumerate(COLS)}
    out.update({'se_' + c: float(se[i]) for i, c in enumerate(COLS)})
    # filter-based profit c - kappa R, block standard error
    pf = blk[:, 0] - KAPPA * blk[:, 3]
    out['Pi'] = float(pf.mean()); out['se_Pi'] = float(pf.std(ddof=1) / np.sqrt(nblk))
    out['V'] = out['v']; out['se_V'] = out['se_v']
    out['innov_gap'] = out['c2'] / SZ ** 2 - (SIGMA - 2 * A * out['v'])
    out['h'] = h; out['dx'] = dx; out['T'] = nmain * h
    if nbin:
        out['hist'] = hist; out['ehmax'] = ehmax
    if stride:
        out['epath'] = epath[:eoff]; out['estep'] = stride * h
    return out
