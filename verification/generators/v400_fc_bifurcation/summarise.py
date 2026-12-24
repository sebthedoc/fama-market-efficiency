"""All numbers of the write-up, from optima.json and the stored fresh-seed runs.
Writes summary.json and prints the tables."""
import json, os
import numpy as np
import scan

H = scan.HERE
load = lambda n: json.load(open(os.path.join(H, n)))
conf = load('runs_confirm.json'); runs = conf + load('runs_bracket.json') + load('runs_bracket2.json')
screen = load('runs_screen.json'); opt = load('optima.json')

def pool(rs, key, ref):
    """Inverse-variance pooled gap of independent runs, its s.e. and chi2."""
    v = np.array([r[key] - ref for r in rs]); s = np.array([r['se_' + key] for r in rs]); w = 1 / s ** 2
    m = float((w * v).sum() / w.sum())
    return m, float(w.sum() ** -0.5), float((w * (v - m) ** 2).sum())

rows = {}
for r in runs:
    if r.get('kind', 'confirm') != 'confirm': continue
    rows.setdefault(r['a'], []).append(r)
out = {}
for a in sorted(rows):
    rs = rows[a]; F = scan.Fc(a); e = dict(a=a, M=rs[0]['M'], L=rs[0]['L'], Fc=F, seeds=[r['seed'] for r in rs], T=rs[0]['T'])
    for name, key in (('ext', 'xf_ext'), ('h', 'xf1'), ('raw', 'raw_ext')):
        e[name], e['se_' + name], e['chi2_' + name] = pool(rs, key, F)
    e['D'], e['se_D'], _ = pool(rs, 'D_ext', 0.0); e['V'] = float(np.mean([r['V'] for r in rs]))
    half = [r for r in conf if r['kind'] == 'halfstep' and r['a'] == a]
    if half:
        r = half[0]; e.update(half_ext=r['xf_ext'] - F, se_half_ext=r['se_xf_ext'], half_h=r['xf1'] - F, se_half_h=r['se_xf1'])
    s = [r for r in screen if r['a'] == a]
    if s: e['screen_best'] = max(r['xf_ext'] for r in s) - F
    e['stiff'] = sorted((r['M'], r['xf_ext'] - F, r['se_xf_ext']) for r in conf if r['kind'] == 'stiff' and r['a'] == a)
    out['%.2f' % a] = e

def crossing(keys, name, deg=1):
    """Weighted polynomial fit of the gap in a; root and its delta-method s.e."""
    a = np.array([out[k]['a'] for k in keys]); y = np.array([out[k][name] for k in keys])
    s = np.array([out[k]['se_' + name] for k in keys])
    X = np.vander(a, deg + 1); W = X / s[:, None]; cov = np.linalg.inv(W.T @ W); c = cov @ W.T @ (y / s)
    root = [z.real for z in np.roots(c) if abs(z.imag) < 1e-12 and a.min() - .02 < z.real < a.max() + .02][0]
    g = -np.vander([root], deg + 1)[0] / np.polyval(np.polyder(c), root)
    chi2 = float((((y - X @ c) / s) ** 2).sum())
    return dict(root=float(root), se=float(np.sqrt(g @ cov @ g)), chi2=chi2, dof=len(a) - deg - 1,
                slope=float(np.polyval(np.polyder(c), root)), points=keys, deg=deg)

fits = dict(ext_linear=crossing(['0.13', '0.14', '0.15', '0.16', '0.17'], 'ext'),
            ext_quadratic=crossing(['0.10', '0.13', '0.14', '0.15', '0.16', '0.17', '0.20'], 'ext', 2),
            ext_two=crossing(['0.15', '0.16'], 'ext'),
            h_linear=crossing(['0.17', '0.20'], 'h'), half_h_linear=crossing(['0.15', '0.20'], 'half_h'),
            half_ext_linear=crossing(['0.15', '0.20'], 'half_ext'))
json.dump(dict(rows=out, fits=fits), open(os.path.join(H, 'summary.json'), 'w'), indent=1)
print('a     M      L      Fc       | ext (se) chi2 | h (se) | raw (se) | halfh | halfext | screen | D | V')
for k, e in out.items():
    print('%s %6.2f %.3f %.5f | %+.5f(%.5f) %.1f | %+.5f(%.5f) | %+.5f(%.5f) | %s | %s | %s | %+.4f(%.4f) | %.3f' % (
        k, e['M'], e['L'], e['Fc'], e['ext'], e['se_ext'], e['chi2_ext'], e['h'], e['se_h'], e['raw'], e['se_raw'],
        '%+.5f(%.5f)' % (e['half_h'], e['se_half_h']) if 'half_h' in e else '-',
        '%+.5f(%.5f)' % (e['half_ext'], e['se_half_ext']) if 'half_ext' in e else '-',
        '%+.5f' % e['screen_best'] if 'screen_best' in e else '-', e['D'], e['se_D'], e['V']))
for k, v in fits.items(): print(k, v)
ck = [r for r in conf if r['kind'] in ('base', 'wide', 'finemesh')]
for r in sorted(ck, key=lambda r: (r['a'], r['kind'])): print(r['kind'], r['a'], '%.8f' % r['xf_ext'], '%.8f' % r['xf1'])
z = [(abs(r['D_ext'] / r['se_D_ext']), r['a'], r['seed']) for r in runs if r.get('kind', 'confirm') in ('confirm', 'halfstep')]
print('runs', len(runs), 'D z>2:', sorted([t for t in z if t[0] > 2], reverse=True), 'of', len(z))
for a in (0.03, 0.06, 0.10, 0.15, 0.20, 0.25): print(a, [(M, '%+.5f' % g, '%.5f' % s) for M, g, s in out['%.2f' % a]['stiff']])
