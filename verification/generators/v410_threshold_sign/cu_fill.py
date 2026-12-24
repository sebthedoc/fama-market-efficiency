"""Fill the two tables of cube_constant_upper.tex from cu_table.out and cu_runs.json (steps h and 2h on one noise path)."""
import json
L = [l.split() for l in open('cu_table.out').read().splitlines()[1:]]
def sci(x):
    m, e = ('%.1e' % float(x)).split('e'); return '$%s\\times10^{%d}$' % (m, int(e))
T = [r'\begin{tabular}{@{}rrrrrr@{}}', r'\toprule', r'$u$ & $k/V_0$ & $F_c(k/3)/\cz$ & bound \eqref{cu:eq:bound} & ratio of losses & $\bar vL^2/V_*$\\', r'\midrule']
for l in L: T.append('%g & %s & %s & %s & %s & %s\\\\' % (float(l[0]), sci(l[1]), l[2], l[3], l[4], l[5]))
T += [r'\bottomrule', r'\end{tabular}']
R = json.load(open('cu_runs.json')); us = sorted({r['u'] for r in R}, reverse=True)
B = [r'\begin{tabular}{@{}rrrrrr@{}}', r'\toprule', r'$u$ & $k/V_0$ & $\E\hat\varphi^2$ & $\E I$ & $\E(I+\hat\varphi^2)$ & $\E\hat\varphi\hat y$\\', r'\midrule']
for u in us:
    f, c = sorted((r for r in R if r['u'] == u), key=lambda r: r['h']); A = f['a2V']
    ex = lambda k: (2 * f[k] - c[k]) / A
    # conservative: errors of the two steps added in quadrature although the noise is common
    er = lambda k: (4 * f['se_' + k] ** 2 + c['se_' + k] ** 2) ** .5 / A
    tot = ex('phi2') + ex('I'); et = er('phi2') + er('I')
    B.append('%g & %s & $%.2f\\,(%.2f)$ & $%.2f\\,(%.2f)$ & $%.2f\\,(%.2f)$ & $%.2f\\,(%.2f)$\\\\' % (u, sci(1.5 * u ** 3), ex('phi2'), er('phi2'), ex('I'), er('I'), tot, et, ex('py'), er('py')))
    print(u, 'raw step h: sum %.2f, step 2h: sum %.2f, Pi %.5f' % ((f['phi2'] + f['I']) / A, (c['phi2'] + c['I']) / A, f['Pi']))
B += [r'\bottomrule', r'\end{tabular}']
s = open('cube_constant_upper.tex').read().replace('@@T1@@', '\n'.join(T)).replace('@@T2@@', '\n'.join(B))
open('cube_constant_upper.tex', 'w').write(s); print('\n'.join(B))
