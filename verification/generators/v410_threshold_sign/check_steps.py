"""Floating-point checks of three identities used in the module: (1) formulas for G, E g phi(g), E phi(g)^2;
(2) D_m = -m N_{m-1} for arbitrary (rho, nu); (3) the score law kills all N_m; (4) sampled run of the rule near lambda = 0.74."""
import math, numpy as np, scan
rng = np.random.default_rng(1); x = np.linspace(-9, 9, 360001); d = x[1] - x[0]
g = np.exp(-x * x / 2) / math.sqrt(2 * math.pi); m, lam = .045, .74; q = 2 * math.sqrt(lam); Q = .5 * math.erfc(q / math.sqrt(2))
ph = m * np.sign(x) * np.maximum(abs(x) - q, 0); G = 2 * ((1 + q * q) * Q - q * math.exp(-q * q / 2) / math.sqrt(2 * math.pi))
print('E phi^2 / m^2 - G = %.1e,  E g phi - 2 m Q = %.1e' % ((ph ** 2 * g).sum() * d / m ** 2 - G, (x * ph * g).sum() * d - 2 * m * Q))
e = rng.normal(size=6); w = rng.dirichlet(np.ones(6)); f = rng.normal(size=6)
rho = lambda k: (w * e ** k).sum() if k >= 0 else 0.; nu = lambda k: (w * f * e ** k).sum()
N = lambda k: nu(k) - nu(0) * rho(k) - (k * rho(k - 1) if k else 0)
print('max |D_m + m N_{m-1}| = %.1e' % max(abs((k * (k - 1) * rho(k - 2) if k > 1 else 0) - k * nu(k - 1) + k * nu(0) * rho(k - 1) + k * N(k - 1)) for k in range(1, 9)))
M, L = 8., 1.; r = np.exp(-.5 * M * np.maximum(abs(x) - L, 0) ** 2); r /= r.sum() * d; p2 = M * np.sign(x) * np.maximum(abs(x) - L, 0)
print('score law: max |N_m| = %.1e' % max(abs(((p2 * x ** k - (k * x ** (k - 1) if k else 0)) * r).sum() * d) for k in range(9)))
a = lam / .1; V0 = .5 / a                      # rule M = 0.045/V0, L = kappa in units Sigma = sigma_z = 1, k = 1/10
r = scan.job(dict(a=a, M=m / V0, L=scan.KAPPA, T=60., seed=77, dx=.00625, G=3., dt=2e-4, burn=5.))
print('lambda = .74: Pi (floating point) = %.6f (%.6f) >= B = 0.000586, F_c = 0.000298' % (r['xf_ext'], r['se_xf_ext']))
