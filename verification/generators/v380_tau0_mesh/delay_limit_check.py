"""Numerical illustration of the delay limit on a fixed reference path.

Reference measure: mu is the OU state, Ytilde = beta int mu dt + B0 with B0 independent of mu.
For a reference price r the order flow is Y = Ytilde - beta int r dt and the posterior weight is
exp(int g(mu - r) dB0 - 1/2 int g^2 dt); on the lattice this is the Bayes update with drift
h(x - r) = beta (x - r) + g(x - r) against the increment dY.  The loop with delay tau uses
r_t = p_{(t - tau)^+}; tau = 0 uses the current price.  All delays are driven by ONE path
(mu, Ytilde), drawn under the reference measure, so the prices are compared pathwise.

Checks: sup_t |p^tau - p^0| decreases towards 0 with tau at a rate near tau^(1/2),
for a bounded Lipschitz rule (beta = 0) and for a penalised barrier rule (beta = M/sz).
"""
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
    return (K @ sp.diags(1.0 / np.asarray(K.sum(axis=0)).ravel())).tocsr()

def prices(h, beta, dYt, grid, K, dt, lag):
    """price path of the loop with delay lag*dt on the reference path with increments dYt of Ytilde."""
    n = len(dYt); pi = np.exp(-grid ** 2 / (2 * 0.6)); pi /= pi.sum()
    p = np.empty(n + 1); p[0] = pi @ grid
    for i in range(n):
        r = p[max(i - lag, 0)]
        hx = h(grid - r)
        dY = dYt[i] - beta * r * dt
        lw = hx * dY - 0.5 * hx * hx * dt
        pi = pi * np.exp(lw - lw.max()); pi = K @ pi; pi /= pi.sum()
        p[i + 1] = pi @ grid
    return p

def experiment(name, h, beta, a=0.25, Sigma=1.0, T=20.0, dt=5e-4, seed=7, lags=(256, 128, 64, 32, 16, 8, 4, 2, 1)):
    rng = np.random.default_rng(seed)
    grid = np.arange(-7, 7 + 1e-9, 0.02); K = kernel(grid, a, Sigma, dt)
    n = int(round(T / dt)); decay = np.exp(-a * dt); s = np.sqrt(Sigma * (1 - decay ** 2) / (2 * a))
    mu = np.empty(n + 1); mu[0] = rng.normal(0, np.sqrt(0.6))
    xi = rng.standard_normal(n)
    for i in range(n): mu[i + 1] = mu[i] * decay + s * xi[i]
    dYt = beta * mu[:-1] * dt + np.sqrt(dt) * rng.standard_normal(n)
    p0 = prices(h, beta, dYt, grid, K, dt, 0)
    print(name + '  [T=%g, dt=%g]' % (T, dt))
    out = []
    for lag in lags:
        d = np.abs(prices(h, beta, dYt, grid, K, dt, lag) - p0).max()
        out.append((lag * dt, d)); print('  tau = %.5f   sup_t |p^tau - p^0| = %.5f' % (lag * dt, d), flush=True)
    d = np.array([x[1] for x in out]); t = np.array([x[0] for x in out])
    slope = np.polyfit(np.log(t[-5:]), np.log(d[-5:]), 1)[0]
    mono = bool(np.all(np.diff(d[-5:]) < 0))
    ok = bool(d[-1] < 0.1 * d[0] and slope > 0.3)
    print('  d(tau_min) < 0.1 d(tau_max) and fitted exponent on the last five %.2f > 0.3: %s   (last five strictly decreasing: %s; not required, a single-path supremum need not be monotone)'
          % (slope, 'PASS' if ok else 'FAIL', mono))
    return ok

if __name__ == '__main__':
    sz = 1.0
    def rules(M, L, cap=1.0):
        bounded = lambda e: M * np.sign(e) * np.minimum(np.maximum(np.abs(e) - L, 0.0), cap) / sz
        barrier = lambda e: M * np.sign(e) * np.maximum(np.abs(e) - L, 0.0) / sz
        return bounded, barrier
    b4, r4 = rules(4.0, 1.0)
    ok1 = experiment('bounded Lipschitz rule eta(e) = 4 sign(e) min((|e|-1)_+, 1), beta = 0 (Ytilde = Y is a Brownian motion)', b4, 0.0, dt=2.5e-4)
    ok2 = experiment('barrier rule eta(e) = 4 sign(e)(|e|-1)_+ = 4 e - 4 clip(e,-1,1), beta = 4 (Ytilde = beta int mu + B0)', r4, 4.0, dt=2.5e-4)
    b20, r20 = rules(20.0, 1.15)
    ok3 = experiment('stiff benchmark barrier rule M = 20, L = 1.15, beta = 20 (delay must be small against M^-2 = 0.0025)',
                     r20, 20.0, dt=5e-5, T=4.0)
    print('ALL PASS' if ok1 and ok2 and ok3 else 'SOME FAIL')
raise SystemExit(0 if ok1 and ok2 and ok3 else 1)
