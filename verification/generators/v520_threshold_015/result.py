"""Applies the decision rule of DESIGN.md to the finished runs and writes RESULT.md."""
import glob, math, json
import an3 as an
from run import excess, records, REF, M0, L0

opt = json.load(open('out/opt.json'))
names = lambda p: sorted(n.split('/')[-1][:-4] for n in glob.glob(f'out/{p}_*.bin'))
conf, d3 = names('conf'), names('d3')
assert len(conf) == 40 and len(d3) == 40 and len(names('step')) == 16
E, se, dc = excess(conf)
E3, se3, d3d = excess(d3)
dy = [a - b for a, b in zip(records(conf)[0], records(d3)[0])] if dc['dropped'] == d3d['dropped'] == 0 else None
step = excess(names('step'))
sysd = {'time step (d/2 runs minus confirmation)': (step[0] - E, math.hypot(step[1], se))}
base = [f'conf_{c:02d}' for c in range(4)]
yb, db = records(base)
for key, lab in (('n512', 'mesh: N = 512 minus 256, paired'), ('win', 'window: H = 14 minus 7 (N = 512 vs 256), paired'),
                 ('n128', 'mesh: N = 128 minus 256, paired'), ('dbl', 'double minus single precision, paired'),
                 ('fa4', 'spectral filter 4 minus 16, paired')):
    y, dd = records(names(key))
    if dd['dropped'] == db['dropped'] == 0 and len(y) == len(yb):
        sysd[lab] = an.stat([a - b for a, b in zip(y, yb)])
    else:
        a, b = an.stat(y), an.stat(yb)
        sysd[lab + ' (unpaired: a record dropped)'] = (a[0] - b[0], math.hypot(a[1], b[1]))
B = sum(abs(v[0]) for v in sysd.values())
verdict = 'NEGATIVE' if E + 3 * se + B < 0 else 'POSITIVE' if E - 3 * se - B > 0 else 'UNDETERMINED'
# checks on the estimator
cf = excess(conf, how=an.crossfit)
lin = excess(conf, ctl=an.OLD_CTL)
re_ = excess(conf, target=an.F_RE, ctl=an.RE_CTL)
quad = an.load([f'out/{n}.bin' for n in conf]); res = an.residuals(quad)
q124 = an.stat([(v - REF) * 1e5 for v in an.combine(res, an.weights([1, 2, 4], 2) + [0])])
levels = [an.stat([(v - REF) * 1e5 for v in res[i]]) for i in range(4)]
per = [excess([n])[:2] for n in conf]
w = [s ** -2 for _, s in per]; mean = sum(a * x for a, (x, _) in zip(w, per)) / sum(w)
chi = sum(a * (x - mean) ** 2 for a, (x, _) in zip(w, per)) / (len(per) - 1)
o = []
o.append('# Hard threshold at lambda = 0.015: result\n')
o.append(f'**{verdict}.** Best hard threshold (M, L) = ({opt["Mstar"]:.3f}, {opt["Lstar"]:.4f}): excess x 1e5 = {E:.3f}, standard error {se:.3f}, '
         f'sum of systematic differences {B:.3f}.\n')
o.append('| quantity | excess x 1e5 | se |\n|---|---|---|')
o.append(f'| best hard threshold, confirmation | {E:.3f} | {se:.3f} |')
o.append(f'| D3 rule (15.23, 1.354), same seeds | {E3:.3f} | {se3:.3f} |')
if dy: o.append('| best minus D3 rule, paired | %.3f | %.3f |' % an.stat(dy))
o.append('\n| systematic term | difference x 1e5 | se |\n|---|---|---|')
for k, v in sysd.items(): o.append(f'| {k} | {v[0]:+.3f} | {v[1]:.3f} |')
o.append('\n| check on the estimator (confirmation runs) | excess x 1e5 | se |\n|---|---|---|')
for i, dt in enumerate(quad['dt']): o.append(f'| raw level dt = {dt:g} | {levels[i][0]:.3f} | {levels[i][1]:.3f} |')
o.append(f'| quadratic on the three finest steps | {q124[0]:.3f} | {q124[1]:.3f} |')
o.append(f'| regression fitted on the other half (cross-fit) | {cf[0]:.3f} | {cf[1]:.3f} |')
o.append(f'| first report\'s linear controls only | {lin[0]:.3f} | {lin[1]:.3f} |')
o.append(f'| realised x e route (noise controls) | {re_[0]:.3f} | {re_[1]:.3f} |')
o.append(f'\nSpread of the 40 chunk estimates: chi2 per degree of freedom {chi:.2f}. Records dropped: confirmation {dc["dropped"]}, D3 rule {d3d["dropped"]}.\n')
o.append('## Rule search (3 x 3 grid, N = 128)\n')
for st in opt['stages']:
    o.append(f'Centre ({st["Mc"]:.3f}, {st["Lc"]:.4f}); maximum at ({st["m"]:+.2f}, {st["l"]:+.2f}) grid steps (M step 8 %, L step 2 %), inside: {st["inside"]}.\n')
    o.append('| L step \\ M step | -1 | 0 | +1 |\n|---|---|---|---|')
    for j in (-1, 0, 1):
        o.append(f'| {j:+d} | ' + ' | '.join('%.3f (%.3f)' % tuple(st['val'][f'{i},{j}']) for i in (-1, 0, 1)) + ' |')
    o.append('')
open('RESULT.md', 'w').write('\n'.join(o) + '\n')
print('\n'.join(o))
