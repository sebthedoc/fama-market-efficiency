"""Independent check of the reversal step in ns:thm:shape(i) for a density on a bounded interval.
f = (2/pi) cos^2(e) on (-pi/2, pi/2), Sigma = sz = 1, s = -2 tan e. Floating point, fixed seed.
de = s dt + sqrt2 dbeta by a drift-implicit step; dp = -s dt + dB, with s taken from the implicit step.
If e_1 is independent of the path of p, all correlations below vanish up to sampling and step error."""
import sys
import numpy as np
seed, n = int(sys.argv[1]), int(sys.argv[2])            # runs: 20261224 400; 1 400; 2 800
rng = np.random.default_rng(seed); M = 200000; print('seed', seed, 'steps', n)
dt = 1.0/n
# start in f by rejection
e = np.empty(0)
while e.size < M:
    u = rng.uniform(-np.pi/2, np.pi/2, 2*M); e = np.concatenate([e, u[rng.random(2*M) < np.cos(u)**2]])
e = e[:M]
inc = np.zeros((4, M))
for i in range(n):
    dW, dB = rng.normal(size=(2, M))*np.sqrt(dt)
    r = e+dW-dB                                   # solve z + 2 dt tan z = r
    lo = np.full(M, -np.pi/2); hi = -lo
    for _ in range(24):
        m = (lo+hi)/2; g = m+2*dt*np.tan(m) > r; hi = np.where(g, m, hi); lo = np.where(g, lo, m)
    z = (lo+hi)/2
    inc[4*i//n] += dB-(z-r)                       # -s dt = 2 dt tan z = r - z
    e = z
print("standard error of a correlation: %.4f" % (1/np.sqrt(M)))
worst = 0
for name, h in (("sin e", np.sin(e)), ("sin^2 e", np.sin(e)**2), ("sin 3e", np.sin(3*e))):
    row = [np.corrcoef(h, g)[0, 1] for q in inc for g in (q, q*q)]
    row += [np.corrcoef(h, inc[2]*inc[3])[0, 1]]
    worst = max(worst, max(map(abs, row))); print(name, " ".join("%+.4f" % x for x in row))
print("largest |correlation| %.4f" % worst)
print("variance of p_1-p_0 (1): %.4f; variance of e_1 (pi^2/12-1/2 = %.4f): %.4f" % (inc.sum(0).var(), np.pi**2/12-.5, e.var()))
print("ok" if worst < 5/np.sqrt(M) else "CHECK: above 5 standard errors")
