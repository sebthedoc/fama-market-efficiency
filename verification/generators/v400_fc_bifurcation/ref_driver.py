"""Driver of the original fixed-lattice filter latfilt.c (used only by crosscheck.py)."""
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

def run(L, M, T, dt, seed, dx, G, sub=(1, 2, 4), nblk=60, burn=20.0, v0=0.6):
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
        pi = np.exp(-grid ** 2 / (2 * v0)); pis.append(np.ascontiguousarray(pi / pi.sum()))
    mu = ctypes.c_double(rng.normal(0, np.sqrt(v0)))
    rmax = max(sub); nst = int(round(T / (dt * rmax))); nb = int(round(burn / (dt * rmax)))
    per = (nst - nb) // nblk; nst = nb + per * nblk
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

