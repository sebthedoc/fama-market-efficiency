"""Filter runs for the profile of cube_constant_upper.tex.  Units Sigma = sigma_z = 1, L = 1, kappa = u, a = 3u/2
(the optimal pair), rule sign(y) min(M(|y|-1)_+, M).  Usage: python3 cu_numerics.py OUT u:M:h:T:c ...; the step is c h and the noise path
is built from the grid h"""
import ctypes, json, math, os, sys, time
import numpy as np
from multiprocessing import Pool
D = ctypes.c_double; P = ctypes.POINTER(D); LG = ctypes.c_long; pt = lambda v: v.ctypes.data_as(P)
def job(s):
    u, M, h, T, cf = map(float, s.split(':')); cf = int(cf); h *= cf; t0 = time.time(); a, L, N = 1.5 * u, 1., M
    if not os.path.exists(os.path.abspath('cu_filter.dylib')):
        raise RuntimeError('cu_filter.dylib is missing; compile it in the directory of this program: cc -O3 -shared -fPIC -o cu_filter.dylib cu_filter.c')
    lib = ctypes.CDLL(os.path.abspath('cu_filter.dylib')); dx = min(.01, .5 * math.sqrt(h)); W = 1 + 7.5 / math.sqrt(M) + 4 * math.sqrt(h)
    n = 2 * int(W / dx) + 1; x = (np.arange(n) - n // 2) * dx
    U = np.where(abs(x) > 1, np.where(abs(x) < 2, .5 * M * (abs(x) - 1) ** 2, M * (abs(x) - 1.5)), 0.)
    r = np.exp(-U - a * x * x / 2); r /= r.sum(); pi = r.copy(); rng = np.random.default_rng(4242 + int(1e4 * u) + int(M))
    st = np.array([rng.choice(x, p=r)]); nb = 40; burn = int(20 / h); per = int((T - 20) / h / nb); tot = burn + per * nb
    acc = np.zeros((nb, 8)); k = 0
    while k < tot:
        m = min(200000, tot - k); z, w = (rng.standard_normal((m, cf)).sum(1) / math.sqrt(cf) for _ in range(2))
        lib.run(D(a), D(M), D(L), D(N), D(h), D(dx), n, LG(burn), LG(per), nb, pt(z), pt(w), LG(m), pt(st), pt(pi), pt(acc), LG(k)); k += m
    A = acc[:, :7] / acc[:, 7:]; mu = A.mean(0); se = A.std(0, ddof=1) / math.sqrt(nb)
    Va = float((r * x * x).sum()); f = np.sign(x) * np.minimum(M * np.maximum(abs(x) - 1, 0), M)
    rev = float((r * x * f).sum()) - mu[2]; Pi = rev - u * mu[4]
    return dict(u=u, a=a, M=M, h=h, T=T, phi2=mu[0], se_phi2=se[0], y2=mu[1], se_y2=se[1], py=mu[2], se_py=se[2], I=mu[6], se_I=se[6],
                a2V=a * a * Va, Va=Va, err=Va - mu[1], Pi=Pi, se_Pi=math.hypot(se[2], u * se[4]), Fc=(1 - u) ** 1.5, secs=time.time() - t0)
if __name__ == '__main__':
    with Pool(3) as p: R = p.map(job, sys.argv[2:], chunksize=1)
    json.dump(R, open(sys.argv[1], 'w'))
    for r in R:
        print('u=%.3f M=%g h=%.1e T=%g | E phihat^2=%.2e(%.0e) I=%.2e(%.0e) a^2V=%.2e | E yhat^2=%.2e E phihat yhat=%+.1e(%.0e) | V=%.4f Pi=%.5f(%.5f) %ds' % (
            r['u'], r['M'], r['h'], r['T'], r['phi2'], r['se_phi2'], r['I'], r['se_I'], r['a2V'], r['y2'], r['py'], r['se_py'], r['err'], r['Pi'], r['se_Pi'], r['secs']))
