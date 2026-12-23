"""Exact Bayes filter on a lattice for the discrete-time model with step dt:
   dQ = phi(mu_t - p_t) dt + sz sqrt(dt) zeta,  mu' = mu e^{-a dt} + s xi,  p_t = E[mu_t | Q].
Several step sizes can be driven by one fine path (common random numbers)."""
import numpy as np, scipy.sparse as sp

def kernel(grid, a, Sigma, dt):
    n = grid.size; dx = grid[1] - grid[0]
    decay = np.exp(-a * dt); s = np.sqrt(Sigma * (1 - decay ** 2) / (2 * a))
    hb = int(np.ceil(7 * s / dx)) + 3
    j = np.arange(n); rows, cols, vals = [], [], []
    for off in range(-hb, hb + 1):
        i = j + off; ok = (i >= 0) & (i < n)
        rows.append(i[ok]); cols.append(j[ok])
        vals.append(np.exp(-(grid[i[ok]] - grid[j[ok]] * decay) ** 2 / (2 * s * s)))
    K = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(n, n))
    K = (K @ sp.diags(1.0 / np.asarray(K.sum(axis=0)).ravel())).tocsr()
    return K, decay, s

def run(L, M, a=0.25, Sigma=1.0, sz=1.0, kappa=np.sqrt(0.2), T=1000.0, dt=1e-3, sub=(1,), seed=0,
        G=6.0, dx=0.025, burn=20.0, nblk=50):
    """sub: multiples of the fine step dt driven by the same path. Returns dict per multiple."""
    rng = np.random.default_rng(seed)
    grid = np.arange(-G, G + dx / 2, dx); n = grid.size
    V0 = Sigma / (2 * a)
    Ks = {r: kernel(grid, a, Sigma, r * dt)[0] for r in sub}
    decay = np.exp(-a * dt); s = np.sqrt(Sigma * (1 - decay ** 2) / (2 * a))
    pis = {}
    for r in sub:
        pi = np.exp(-grid ** 2 / (2 * 0.6)); pis[r] = pi / pi.sum()
    mu = rng.normal(0, np.sqrt(0.6))
    rmax = max(sub); nst = int(round(T / (dt * rmax))); nb = int(round(burn / (dt * rmax)))
    per = max((nst - nb) // nblk, 1)
    acc = {r: np.zeros((nblk, 6)) for r in sub}; cnt = {r: np.zeros(nblk) for r in sub}
    sq = sz * np.sqrt(dt); isz2 = 1 / sz ** 2
    dB = {r: 0.0 for r in sub}; mu0 = {r: mu for r in sub}
    chunk = 100000
    for big in range(nst):
        if big % (chunk // rmax) == 0:
            xi = rng.standard_normal(chunk); ze = rng.standard_normal(chunk); k = 0
        ib = (big - nb) // per if big >= nb else -1
        for f in range(rmax):
            # fine step f of the big step; a filter with multiple r acts at f % r == 0 (start) and (f+1) % r == 0 (end)
            for r in sub:
                if f % r == 0:
                    mu0[r] = mu; dB[r] = 0.0
            z = sq * ze[k]; munew = mu * decay + s * xi[k]; k += 1
            for r in sub:
                dB[r] += z
                if (f + 1) % r == 0:
                    pi = pis[r]; h = r * dt
                    p = pi @ grid; eg = grid - p
                    ae = np.abs(eg); ph = M * np.sign(eg) * np.maximum(ae - L, 0.0)
                    piph = pi * ph
                    xhat = piph.sum(); c = piph @ eg; absx = np.abs(piph).sum(); v = pi @ (eg * eg)
                    e = mu0[r] - p; x = M * np.sign(e) * max(abs(e) - L, 0.0)
                    if 0 <= ib < nblk:
                        acc[r][ib] += (c, c * c, v, absx, x * e - kappa * abs(x), xhat * xhat); cnt[r][ib] += 1
                    dQ = x * h + dB[r]
                    lw = ph * (dQ * isz2) - ph * ph * (0.5 * h * isz2)
                    pi = pi * np.exp(lw - lw.max())
                    pi = Ks[r] @ pi
                    pis[r] = pi / pi.sum()
            mu = munew
    out = {}
    for r in sub:
        good = cnt[r] > 0
        b = acc[r][good] / cnt[r][good][:, None]
        out[r] = b          # block means: c, c^2, v, absx, raw flow, xhat^2
    return out

def summarize(b, a=0.25, Sigma=1.0, kappa=np.sqrt(0.2)):
    pi = b[:, 0] - kappa * b[:, 3]; D = Sigma - 2 * a * b[:, 2] - b[:, 1]
    nb = len(pi); se = lambda y: y.std(ddof=1) / np.sqrt(nb)
    beta = np.cov(pi, D)[0, 1] / D.var(ddof=1)
    picv = pi - beta * D
    return dict(Pi=pi.mean(), se=se(pi), Pi_cv=picv.mean(), se_cv=se(picv), V=b[:, 2].mean(), c=b[:, 0].mean(),
                c2=b[:, 1].mean(), varc=b[:, 1].mean() - b[:, 0].mean() ** 2, D=D.mean(), seD=se(D),
                raw=b[:, 4].mean(), absx=b[:, 3].mean())
