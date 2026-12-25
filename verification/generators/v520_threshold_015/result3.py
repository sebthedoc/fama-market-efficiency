"""Applies DESIGN3.md to the finished runs; writes RESULT.md."""
import glob, math
import an3 as an

REF = an.Fc(0.1 / 3, 0.15)
MC = list(range(an.F_DI, an.F_DI + an.NDI))          # martingale controls only

def files(prefix):
    return sorted(f for f in glob.glob(f'out/{prefix}*.bin') if 'done' in open(f[:-4] + '.err').read())

def fit(paths):
    """frozen coefficients per step size {dt: beta}; records with a control beyond 15 sd are left out of the fit"""
    D = an.load(paths)
    out, n = {}, D['n']
    bad = set()
    for i in range(len(D['dt'])):
        for f in MC:
            c = D['c'][i][f]
            m = sum(c) / n
            s = math.sqrt(sum((v - m) ** 2 for v in c) / n) or 1
            bad |= {k for k, v in enumerate(c) if abs(v - m) > 15 * s}
    keep = [k for k in range(n) if k not in bad]
    for i, dt in enumerate(D['dt']):
        y = [D['c'][i][an.F_ID][k] for k in keep]
        X = [[D['c'][i][f][k] for k in keep] for f in MC]
        m = len(keep)
        mx = [sum(c) / m for c in X]
        my = sum(y) / m
        Xc = [[v - mu for v in c] for c, mu in zip(X, mx)]
        sc = [math.sqrt(sum(v * v for v in c) / m) or 1.0 for c in Xc]
        Xc = [[v / s for v in c] for c, s in zip(Xc, sc)]
        p = len(MC)
        G = [[0.0] * p for _ in range(p)]
        for a in range(p):
            for b in range(a, p):
                G[a][b] = G[b][a] = sum(map(float.__mul__, Xc[a], Xc[b]))
            G[a][a] += 1e-10 * m
        beta = an.solve(G, [sum(map(float.__mul__, c, [v - my for v in y])) for c in Xc])
        out[round(dt, 8)] = [b / s for b, s in zip(beta, sc)]
    return out, len(bad)

def adjusted(path, beta):
    """(records of the cubic-in-dt excess x 1e5, number dropped)"""
    D = an.load([path])
    res = []
    for i, dt in enumerate(D['dt']):
        y = list(D['c'][i][an.F_ID])
        for b, f in zip(beta[round(dt, 8)], MC):
            y = [v - b * x for v, x in zip(y, D['c'][i][f])]
        res.append(y)
    m = [round(x / D['dt'][0]) for x in D['dt']]
    return [(v - REF) * 1e5 for v in an.combine(res, an.weights(m, 3))], D['dropped'], res

def summary(paths, beta):
    chunks = [adjusted(p, beta) for p in paths]
    means = [sum(c[0]) / len(c[0]) for c in chunks]
    allr = [v for c in chunks for v in c[0]]
    E = sum(allr) / len(allr)
    K = len(means)
    mm = sum(means) / K
    se = math.sqrt(sum((x - mm) ** 2 for x in means) / (K - 1) / K)
    return dict(E=E, se=se, means=means, rec=allr, chunks=chunks, drop=sum(c[1] for c in chunks))

if __name__ == '__main__':
    beta, nbad = fit(files('m256_'))
    beta2, nbad2 = fit(files('tr3_'))
    beta_all = {**beta2, **beta}                  # shared step sizes use the d coefficients
    best, d3 = summary(files('f_'), beta_all), summary(files('f3_'), beta_all)
    st = summary(files('sf_'), beta_all)
    assert len(best['means']) == 32 and len(d3['means']) == 16 and len(st['means']) == 8
    E, se = best['E'], best['se']
    r = sorted(best['rec'], key=lambda v: abs(v - E), reverse=True)
    trim = sum(r[10:]) / len(r[10:])
    sm = sorted(best['means'])
    median = 0.5 * (sm[15] + sm[16])
    acc_a, acc_b = abs(trim - E) < se, abs(median - E) < 2 * se
    base = [f'out/f_{c:02d}.bin' for c in range(4)]
    yb = [v for p in base for v in adjusted(p, beta_all)[0]]
    syst = {'finer step (d/2 runs minus evaluation)': (st['E'] - E, math.hypot(st['se'], se))}
    for key, lab in (('q128_', 'mesh N = 128 minus 256, paired'), ('q512_', 'mesh N = 512 minus 256, paired'),
                     ('qwin_', 'window H = 10 minus 5 (N 512 vs 256), paired'), ('qdbl_', 'double minus single, paired'),
                     ('qfa_', 'spectral filter 4 minus 16, paired'), ('qlo_', 'cut-off 3.5 minus 4, paired'), ('qhi_', 'cut-off 4.5 minus 4, paired')):
        other = [adjusted(p, beta_all) for p in files(key)]
        y = [v for c in other for v in c[0]]
        if len(y) == len(yb):
            syst[lab] = an.stat([a - b for a, b in zip(y, yb)])
        else:
            a, b = an.stat(y), an.stat(yb)
            syst[lab + ' (unpaired: record dropped)'] = (a[0] - b[0], math.hypot(a[1], b[1]))
    B = sum(abs(v[0]) for v in syst.values())
    if not (acc_a and acc_b):
        verdict = 'CANNOT BE HAD THIS WAY (acceptance test failed)'
    else:
        verdict = 'NEGATIVE' if E + 3 * se + B < 0 else 'POSITIVE' if E - 3 * se - B > 0 else 'UNDETERMINED'
    o = ['# Hard threshold at lambda = 0.015 (a = 0.15): verdict\n',
         f'**{verdict}.** Excess x 1e5 of the best hard threshold found: {E:.3f}, standard error {se:.3f}, sum of systematic differences {B:.3f}; '
         f'E + 3 se + B = {E + 3*se + B:.3f}.\n',
         '| quantity | excess x 1e5 | se |', '|---|---|---|',
         f'| best rule (15.416, 1.3582), 32 chunks | {E:.3f} | {se:.3f} |',
         f'| D3 rule (15.23, 1.354), 16 chunks | {d3["E"]:.3f} | {d3["se"]:.3f} |',
         f'| best rule at d/2, 8 chunks | {st["E"]:.3f} | {st["se"]:.3f} |',
         '\n| acceptance | value | limit | passed |', '|---|---|---|---|',
         f'| move when 10 most extreme records are removed | {trim - E:+.3f} | {se:.3f} | {acc_a} |',
         f'| median of chunk means minus value | {median - E:+.3f} | {2*se:.3f} | {acc_b} |',
         '\n| systematic term | difference x 1e5 | se |', '|---|---|---|']
    o += [f'| {k} | {v[0]:+.3f} | {v[1]:.3f} |' for k, v in syst.items()]
    lv = [an.stat([(v - REF) * 1e5 for c in best['chunks'] for v in c[2][i]]) for i in range(4)]
    m3 = [sum(w * c[2][i][k] for i, w in enumerate(an.weights([1, 2, 4], 2))) for c in best['chunks'] for k in range(len(c[2][0]))]
    q = an.stat([(v - REF) * 1e5 for v in m3])
    ols = an.load(files('f_'))
    o += ['\n| check | excess x 1e5 | se |', '|---|---|---|']
    o += [f'| level dt = {dt:g} (no extrapolation) | {lv[i][0]:.3f} | {lv[i][1]:.3f} |' for i, dt in enumerate((0.0005, 0.001, 0.002, 0.004))]
    o.append(f'| quadratic on the three finest steps | {q[0]:.3f} | {q[1]:.3f} |')
    for how, lab in ((an.residuals, 'coefficients refitted on the evaluation records'), (an.crossfit, 'cross-fit on the evaluation records')):
        y = an.combine(how(ols, an.F_ID, MC), an.weights([1, 2, 4, 8], 3))
        e, s = an.stat(y)
        o.append(f'| {lab} | {(e - REF)*1e5:.3f} | {s*1e5:.3f} |')
    o.append(f'\nBreakdown records dropped: {best["drop"]} (best), {d3["drop"]} (D3), {st["drop"]} (d/2). '
             f'Records left out of the coefficient fit only: {nbad} and {nbad2} (training).')
    open('RESULT.md', 'w').write('\n'.join(o) + '\n')
    print('\n'.join(o))
