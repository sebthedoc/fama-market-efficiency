"""Writes tables_generated.tex from the results_*.json files; prints the summary statistics."""
import json
import numpy as np

load = lambda n: json.load(open(n))
key = lambda r: (r['sig'], r['k'], r['chi'])
club = {key(r): r for r in load('results_club_coarse.json')}
opn = load('results_desks.json')
mono = load('results_prop1.json')
fine = load('results_prop_fine.json')
cf = {key(r): r for r in load('results_club_fine.json')}


def mmm(v):
    v = list(v)
    return (min(v), float(np.median(v)), max(v))


def f3(x):
    return '%.3f' % x


T = []
w = T.append
# table 1: open desks against the club
w(r'\newcommand{\TabOpen}{\begin{tabular}{ccc|cc|cccccc}\toprule')
w(r'&&&\multicolumn{2}{c|}{club}&\multicolumn{6}{c}{open desks}\\')
w(r'\(\sigma\)&\(k\)&\(\chi\)&\(N^*\)&\(V/\underline V\)&\(N^*\)&\(s\)&\(g\)&\(V\)&\(V/\underline V\)&\(V/\underline V^{\rm b}\)\\\midrule')
for r in opn:
    c = club[key(r)]
    cc = '%d&%s' % (c['N'], f3(c['r_VJ'])) if c['N'] else '0&'
    if r['N']:
        oo = '%d&%.4f&%.4f&%.4f&%s&%s' % (r['N'], r['s'], r['g'], r['V'], f3(r['r']), f3(r['rb']))
    else:
        oo = r'0&\multicolumn{5}{c}{no entry}'
    w('%.1f&%.2f&%.3f&%s&%s\\\\' % (r['sig'], r['k'], r['chi'], cc, oo))
w(r'\bottomrule\end{tabular}}')
# table 2: proprietary desk, one insider, coarse batches
w(r'\newcommand{\TabMono}{\begin{tabular}{ccc|ccccccc}\toprule')
w(r'\(\sigma\)&\(k\)&\(\chi\)&\(s\)&\(g\)&\(V\)&\(s_{\rm J}\)&\(g_{\rm J}\)&\(V/\underline V\)&\(V/\underline V^{\rm b}\)\\\midrule')
for r in mono:
    if r['eq']:
        q = r['eq'][0]
        w('%.1f&%.2f&%.3f&%.4f&%.4f&%.4f&%.4f&%.4f&%s&%.5f\\\\' % (r['sig'], r['k'], r['chi'], q['s'], q['g'], q['V'], q['sJ'], q['gJ'], f3(q['r']), q['rb']))
    else:
        w('%.1f&%.2f&%.3f&\\multicolumn{7}{c}{no equilibrium with entry}\\\\' % key(r))
w(r'\bottomrule\end{tabular}}')
# table 3: proprietary desks, fine batches
w(r'\newcommand{\TabFine}{\begin{tabular}{ccc|cc|ccccc|cccc}\toprule')
w(r'&&&\multicolumn{2}{c|}{club}&\multicolumn{5}{c|}{desks, most precise end}&\multicolumn{4}{c}{desks, least precise end}\\')
w(r'\(\sigma\)&\(k\)&\(\chi\)&\(N^*\)&\(V/\underline V^{\rm b}\)&\(N^*\)&\(s\)&\(g\)&\(V/\underline V\)&\(V/\underline V^{\rm b}\)&\(N^*\)&\(s\)&\(V/\underline V\)&\(V/\underline V^{\rm b}\)\\\midrule')
for r in fine:
    c = cf[key(r)]
    cc = '%d&%s' % (c['N'], f3(c['rb'])) if c['N'] else '0&'
    a, b = r['lo'], r['hi']
    if a['N']:
        aa = '%d&%.4f&%.4f&%s&%s' % (a['N'], a['s'], a['g'], f3(a['r']), f3(a['rb']))
    else:
        aa = r'0&\multicolumn{4}{c|}{no entry}'
    bb = '%d&%.4f&%s&%s' % (b['N'], b['s'], f3(b['r']), f3(b['rb'])) if b['N'] else r'0&\multicolumn{3}{c}{no entry}'
    w('%.1f&%.2f&%.3f&%s&%s&%s\\\\' % (r['sig'], r['k'], r['chi'], cc, aa, bb))
w(r'\bottomrule\end{tabular}}')
# summary
S = {}
S['club coarse'] = [r for r in club.values() if r['N']]
act = [r for r in opn if r['N']]
P = [q for r in mono for q in r['eq']]
FL = [r['lo'] for r in fine if r['lo']['N']]
FH = [r['hi'] for r in fine if r['hi']['N']]
CF = [r for r in cf.values() if r['N']]
rows = [('club, \\(\\Delta=0.1\\)', [r['r_VJ'] for r in S['club coarse']], [r['r_VJb'] for r in S['club coarse']]),
        ('open desks, \\(\\Delta=0.1\\)', [r['r'] for r in act], [r['rb'] for r in act]),
        ('own desk, \\(N=1\\) imposed, \\(\\Delta=0.1\\)', [r['r'] for r in P], [r['rb'] for r in P]),
        ('club, \\(\\Delta=0.01\\)', [r['r'] for r in CF], [r['rb'] for r in CF]),
        ('own desks, \\(\\Delta=0.01\\), precise end', [r['r'] for r in FL], [r['rb'] for r in FL]),
        ('own desks, \\(\\Delta=0.01\\), coarse end', [r['r'] for r in FH], [r['rb'] for r in FH])]
w(r'\newcommand{\TabSum}{\begin{tabular}{lc|ccc|ccc}\toprule')
w(r'&&\multicolumn{3}{c|}{\(V/\underline V\)}&\multicolumn{3}{c}{\(V/\underline V^{\rm b}\)}\\')
w(r'institution&points&min&median&max&min&median&max\\\midrule')
for name, a, b in rows:
    w('%s&%d&%s&%s&%s&%s&%s&%s\\\\' % ((name, len(a)) + tuple(f3(x) for x in mmm(a)) + tuple(f3(x) for x in mmm(b))))
    print(name, len(a), mmm(a), mmm(b))
w(r'\bottomrule\end{tabular}}')
open('tables_generated.tex', 'w').write('\n'.join(T) + '\n')

share = lambda q: (q['s'] - q['sJ']) / (q['V'] - q['VJ'])
print('open: s>sJ', sum(r['s'] > r['sJ'] for r in act), 'g<gJ', sum(r['g'] < r['gJ'] for r in act), 'share where g>=gJ', [share(r) for r in act if r['g'] >= r['gJ']])
print('open: V>club', sum(r['V'] > club[key(r)]['V'] + 1e-9 for r in act), 'N<=club', sum(r['N'] <= club[key(r)]['N'] for r in act))
for nm, A in (('mono', P), ('fine lo', FL), ('fine hi', FH)):
    print(nm, 's>sJ', sum(a['s'] > a['sJ'] for a in A), 'g>gJ', sum(a['g'] > a['gJ'] for a in A), 'share', mmm(map(share, A)))
for nm, A in (('fine lo', FL), ('fine hi', FH)):
    for n1 in (True, False):
        B = [a for a in A if (a['N'] == 1) == n1]
        print(nm, 'N=1' if n1 else 'N>=2', len(B), 'rb', mmm(a['rb'] for a in B), 'r', mmm(a['r'] for a in B), 'maxN', max(a['N'] for a in B))
