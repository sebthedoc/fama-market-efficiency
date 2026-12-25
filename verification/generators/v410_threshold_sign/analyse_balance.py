"""(1) Exact sign criterion evaluated on the stored paths of the earlier filter runs (path given as argv[1];
default ../v400_fc_bifurcation/runs_confirm.json, which gives the saved output) and on
runs_large_a.json.  (2) shape constant j.  (3) reflection closure against F_c(k/3).  All floating point."""
import json, sys, math
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
K = 0.1; KAP = math.sqrt(2 * K)
Fc = lambda a: (1 - (4 * a * K / 3) ** (1 / 3)) ** 1.5
rich = lambda f: (8 * f['1'] - 6 * f['2'] + f['4']) / 3
def balance(rs):
    """gain G = 2a(Le^2/3 - V), loss = Var c, Le = E c / E|x|; block jackknife error of loss - gain."""
    a = rs[0]['a']; st = {s: np.vstack([np.asarray(r['blocks'][s]) for r in rs]) for s in ('1', '2', '4')}
    def f(mask):
        out = {}
        for s, b in st.items():
            c, c2, v, ax = b[mask][:, :4].mean(0)
            Le = c / ax; out[s] = np.array([Le, v, 2 * a * (Le ** 2 / 3 - v), c2 - c * c])
        return rich(out)
    n = len(st['1']); full = f(np.ones(n, bool))
    jk = np.array([f(np.arange(n) != i) for i in range(n)])
    d = jk[:, 3] - jk[:, 2]; ser = lambda x: math.sqrt((n - 1) / n * ((x - x.mean()) ** 2).sum())
    return full, ser(jk[:, 2]), ser(jk[:, 3]), ser(d)
print('lambda    a      Le     V     gain 2a(Le^2/3-V) (se)   loss Var c (se)   loss/gain   Pi-F_c sign predicted for Le=Lc')
import os
runs = json.load(open(sys.argv[1] if len(sys.argv) > 1 else
                       os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v400_fc_bifurcation', 'runs_confirm.json')))
groups = {}
for r in runs:
    if r['kind'] == 'confirm': groups.setdefault(r['a'], []).append(r)
for a in sorted(groups):
    f, s1, s2, sd = balance(groups[a]); Lc = (3 * KAP / (2 * a)) ** (1 / 3)
    print('%.4f  %.2f  %.4f  %.4f  %.5f (%.5f)  %.5f (%.5f)  %.3f   Lc=%.4f' % (a * K, a, f[0], f[1], f[2], s1, f[3], s2, f[3] / f[2], Lc))
print('large a, best (M,L) of a coarse scan, single path T = 80:')
big = {}
for r in json.load(open('runs_large_a.json')): big.setdefault(r['a'], []).append(r)
for a in sorted(big):
    r = max(big[a], key=lambda r: r['xf_ext']); f, s1, s2, sd = balance([r])
    print('%.2f  a=%.1f M=%g L=%.2f  Pi=%.5f (%.5f) F_c=%.5f excess=%+.5f | gain %.4f loss %.4f ratio %.3f' % (a * K, a, r['M'], r['L'], r['xf_ext'], r['se_xf_ext'], Fc(a), r['xf_ext'] - Fc(a), f[2], f[3], f[3] / f[2]))
print('shape constant j(Mt) = V R0^2, and 3 2^{-2/3} j^{1/3} against (3/2)^{2/3} = %.5f' % 1.5 ** (2 / 3))
for Mt in (0, .5, 2, 8, 20, 50, 160, 1000):
    M, L = (1., 0.) if Mt == 0 else (Mt, 1.); s = 1 / math.sqrt(M)
    U = lambda e: .5 * M * max(e - L, 0) ** 2
    ends = [L, L + 3 * s, L + 12 * s]
    I = lambda g: 2 * ((quad(g, 0, L)[0] if L else 0) + quad(g, L, ends[1])[0] + quad(g, ends[1], ends[2])[0])
    Z = I(lambda e: math.exp(-U(e))); V = I(lambda e: e * e * math.exp(-U(e))) / Z; j = V * (2 / Z) ** 2
    print('  Mt=%-6g j=%.5f  constant=%.5f' % (Mt, j, 3 * 2 ** (-2 / 3) * j ** (1 / 3)))
print('reflection closure at L = L_c against F_c(k/3):')
for lam in (.0001, .001, .003, .0156, .025, .1, .25, .5, .7):
    a = lam / K; L = (3 * KAP / (2 * a)) ** (1 / 3)
    def vtr(V):
        D = 2 - 2 * a * V; w = lambda e: math.exp(-a * e * e / D); return quad(lambda e: e * e * w(e), 0, L)[0] / quad(w, 0, L)[0]
    V = brentq(lambda V: vtr(V) - V, 0, min(L * L / 3, .5 / a)); P = math.sqrt(1 - 2 * a * V) * (1 - KAP / L)
    print('  lambda=%-7g V/(L^2/3)=%.4f  closure=%.6f  F_c=%.6f  excess=%+.6f  2/45*eps^2=%.6f' % (lam, 3 * V / L ** 2, P, Fc(a), P - Fc(a), 2 / 45 * (a * L * L) ** 2))
