"""Floating check of uniqueness_ext.tex with the collocation solver of slow_relaxation.py (260 bits).
(1) a=0: k and its elasticity in tau, N=1,2,3,10. (2) N=1, iota->0: gamma_1 grows with chi/gamma_1 fixed, k/gamma_1 converges."""
import numpy as np
from multiprocessing import Pool
from flint import arb
import slow_relaxation as S
def one(c):
    N, a2, q, chi, g1, lab = c
    try: k, e, mu = S.solve((N, arb(a2), arb(q), arb(chi)), arb(g1).log(), 36)
    except Exception as ex: return c, None, repr(ex)[:60]
    return c, k, e
if __name__ == '__main__':
    rng = np.random.default_rng(5); C = []
    for N in (1, 2, 3, 10):
        for _ in range(12): C.append((N, 1., float(1-10**rng.uniform(-4, -.2)), float(10**rng.uniform(-3, 3)), float(10**rng.uniform(0, 4)), 'a0'))
    for q in (.5, .95):
        for x in (.1, 10.): C += [(1, .9, q, x*g, g, 'i0') for g in (1e3, 1e5, 1e7)]
    with Pool(2) as p: R = p.map(one, C, chunksize=2)
    A = [r for r in R if r[0][5] == 'a0']; G = [r for r in A if r[1] is not None]
    print('a=0: solved %d of %d, elasticity of k min %.5f max %.5f'%(len(G), len(A), min(r[2] for r in G), max(r[2] for r in G)))
    for r in A:
        if r[1] is None: print('  unsolved', r)
    for c, k, e in R:
        if c[5] == 'i0': print('N=1 q=%.2f chi/gamma_1=%-4g gamma_1=%.0e  k/gamma_1=%s elasticity=%s'%(c[2], c[3]/c[4], c[4], k if k is None else '%.8f'%(k/c[4]), e))
