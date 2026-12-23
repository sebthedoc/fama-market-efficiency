"""Grid Bayesian filter for a privately adaptive insider with exact Bayesian pricing.

Model (time step dt):
    mu' = mu*exp(-a dt) + s*xi,      s^2 = Sigma*(1-exp(-2a dt))/(2a)   (Sigma*dt if a=0)
    dQ  = phi(mu - p) dt + sigma_z*sqrt(dt)*zeta
    p   = E[mu | Q]  (posterior mean on the grid),  e = mu - p
The insider's rate x = phi(e) is a function of the private error; capacity is
rented on demand, K = |x|/sqrt(2k), so the cost flow is kappa*|x|, kappa = sqrt(2k).
The market maker's posterior density of mu is carried on a lattice.  For a > 0 the
lattice is fixed; for a = 0 it is a window that is rolled by whole cells so that it
follows the price.
"""
import numpy as np
import scipy.sparse as sp


def run_filter(phi, a, Sigma, sz, kappa, T, dt, seed, G=8.0, dx=0.02,
               prior_sd=None, burn=0.1, record_shape=False, e0=None,
               prior_density=None, shape_times=None):
    rng = np.random.default_rng(seed)
    n = int(round(2 * G / dx)) + 1
    grid = np.linspace(-G, G, n)
    nsteps = int(round(T / dt))
    if a > 0:
        decay = np.exp(-a * dt)
        s = np.sqrt(Sigma * (1 - decay ** 2) / (2 * a))
    else:
        decay = 1.0
        s = np.sqrt(Sigma * dt)
    hb = int(np.ceil(7 * s / dx)) + 1
    if a > 0:
        rows, cols, vals = [], [], []
        j = np.arange(n)
        for off in range(-hb - 2, hb + 3):
            i = j + off
            ok = (i >= 0) & (i < n)
            w = np.exp(-(grid[i[ok]] - grid[j[ok]] * decay) ** 2 / (2 * s * s))
            rows.append(i[ok]); cols.append(j[ok]); vals.append(w)
        K = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(n, n))
        colsum = np.asarray(K.sum(axis=0)).ravel()
        K = (K @ sp.diags(1.0 / colsum)).tocsr()
    else:
        off = np.arange(-hb, hb + 1)
        ker = np.exp(-(off * dx) ** 2 / (2 * s * s)); ker /= ker.sum()
    # prior
    if prior_density is not None:
        pi = prior_density(grid).astype(float)
    else:
        sd = prior_sd if prior_sd is not None else 0.5
        pi = np.exp(-grid ** 2 / (2 * sd * sd))
    pi /= pi.sum()
    # true state drawn from the prior
    if e0 is None:
        mu = rng.choice(grid, p=pi) + (rng.random() - 0.5) * dx
    else:
        mu = e0
    center = 0.0  # lattice offset (a = 0 only)
    nb = int(burn * nsteps)
    acc = dict(c=0.0, c2=0.0, absx=0.0, v=0.0, xe=0.0, absx_raw=0.0, e2_raw=0.0,
               xhat2=0.0, tv=0.0, m4=0.0, cnt=0)
    shapes = []
    NB = 20
    bd = np.zeros(NB); bpi = np.zeros(NB); bn = np.zeros(NB)
    shape_idx = set(int(round(t / dt)) for t in (shape_times or []))
    xi = rng.standard_normal(nsteps)
    zeta = rng.standard_normal(nsteps)
    sqdt = np.sqrt(dt)
    inv_sz2 = 1.0 / sz ** 2
    for it in range(nsteps):
        g = grid + center
        p = float(pi @ g)
        eg = g - p
        ph = phi(eg)
        xhat = float(pi @ ph)
        c = float(pi @ (eg * ph))
        if it >= nb:
            absx = float(pi @ np.abs(ph))
            v = float(pi @ (eg * eg))
            x = float(phi(np.array([mu - p]))[0])
            e = mu - p
            acc['c'] += c; acc['c2'] += (c - 0.0) ** 2; acc['absx'] += absx; acc['v'] += v
            acc['xe'] += x * e; acc['absx_raw'] += abs(x); acc['e2_raw'] += e * e
            acc['xhat2'] += xhat * xhat; acc['cnt'] += 1
            acc['m4'] += float(pi @ (eg ** 4))
            ib = min(NB - 1, (it - nb) * NB // max(nsteps - nb, 1))
            bd[ib] += Sigma - 2 * a * v - c * c * inv_sz2; bpi[ib] += c - kappa * absx; bn[ib] += 1
        else:
            x = float(phi(np.array([mu - p]))[0])
        if it in shape_idx or (record_shape and it >= nb and it % 2000 == 0):
            # posterior of e on a common error lattice
            eg_common = np.linspace(-4, 4, 401)
            shapes.append(np.interp(eg_common, eg, pi / dx, left=0, right=0))
        dQ = x * dt + sz * sqdt * zeta[it]
        # Bayes update with the innovation likelihood
        lw = ph * (dQ * inv_sz2) - ph * ph * (0.5 * dt * inv_sz2)
        lw -= lw.max()
        pi = pi * np.exp(lw)
        # propagate
        if a > 0:
            pi = K @ pi
        else:
            pi = np.convolve(pi, ker, mode='same')
        pi /= pi.sum()
        mu = mu * decay + s * xi[it]
        if a == 0:
            # roll the window by whole cells to follow the price
            pm = float(pi @ grid)
            k = int(np.round(pm / dx))
            if k != 0:
                pi = np.roll(pi, -k)
                if k > 0:
                    pi[-k:] = 0.0
                else:
                    pi[:-k] = 0.0
                pi /= pi.sum()
                center += k * dx
    m = acc['cnt']
    out = {k_: acc[k_] / m for k_ in acc if k_ != 'cnt'}
    out['Pi_rb'] = out['c'] - kappa * out['absx']          # Rao-Blackwellised profit
    out['Pi_raw'] = out['xe'] - kappa * out['absx_raw']    # path estimate
    out['V_rb'] = out['v']
    out['V_raw'] = out['e2_raw']
    out['innov_lhs'] = out['c2'] / sz ** 2                 # should equal Sigma - 2 a V
    out['innov_rhs'] = Sigma - 2 * a * out['v']
    bd /= bn; bpi /= bn
    out['innov_gap'] = float(bd.mean()); out['innov_gap_se'] = float(bd.std(ddof=1) / np.sqrt(NB))
    out['Pi_se'] = float(bpi.std(ddof=1) / np.sqrt(NB))
    if shapes:
        out['shapes'] = np.array(shapes)
    return out


def phi_soft(L, M):
    """Penalised reflection: x = M*sign(e)*(|e|-L)_+ ."""
    def f(e):
        return M * np.sign(e) * np.maximum(np.abs(e) - L, 0.0)
    return f


def phi_lin(beta):
    return lambda e: beta * e
