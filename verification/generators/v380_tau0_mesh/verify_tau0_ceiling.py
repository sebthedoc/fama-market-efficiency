"""Checks behind the mesh study section. Reads mesh_main.json (written by mesh_study.py); runs in seconds.
1. F_c(k/3) at the benchmark.  2. Moment errors of the lattice transition kernel at each (dx, h).
3. Reproduction of the stored reference value.  4. Mesh, domain, seed and time-step consistency.
5. Margins over F_c(k/3) with cross-fitted standard errors.  6. Pooled estimate."""
import json, os, numpy as np
from mesh_study import Fc, band_kernel, A, SIGMA, KCOST
HERE = os.path.dirname(os.path.abspath(__file__))
ok = True
def check(name, cond, info=''):
    global ok; ok &= bool(cond); print('%s  %s  %s' % ('PASS' if cond else 'FAIL', name, info))

fc = Fc(KCOST / 3); check('F_c(k/3) = 0.55848', abs(fc - 0.55848) < 5e-6, '%.6f' % fc)
for dx in (0.025, 0.0125, 0.00625):
    grid = np.arange(-6, 6 + dx / 2, dx)
    for h in (1.25e-4, 2.5e-4, 5e-4, 1e-3):
        _, _, _, s, dv, dm = band_kernel(grid, A, SIGMA, h)
        print('   kernel dx=%.5f h=%.3e  s/dx=%.3f  max|var/s^2-1|=%.1e  max|mean err|/s=%.1e' % (dx, h, s / dx, dv, dm))
        if abs(dx - 0.025) < 1e-12 and abs(h - 2.5e-4) < 1e-12:
            check('reference lattice (dx=0.025) under-resolves the kernel at h=2.5e-4', dv > 5e-3, 'variance error %.1e' % dv)
        if dx <= 0.0125 and h >= 2.5e-4:
            ok &= dv < 1e-9
R = json.load(open(os.path.join(HERE, 'mesh_main.json')))['runs']
def get(M, L, dx, G, seed, dt=2.5e-4):
    for r in R:
        if (r['M'], r['L'], r['dx'], r['G'], r['seed'], r['dt']) == (M, L, dx, G, seed, dt): return r
    raise KeyError((M, L, dx, G, seed, dt))
ref = get(20, 1.15, 0.025, 6.0, 11)
check('reference run reproduced (stored 0.55950 (0.00007), cv slope in sample)', abs(ref['cv_quad'] - 0.5594969056402731) < 2e-7, '%.7f' % ref['cv_quad'])
h1, h2 = get(20, 1.15, 0.0125, 6.0, 11), get(20, 1.15, 0.00625, 6.0, 11)
check('same path: dx=0.0125 and dx=0.00625 agree to 1e-5', abs(h1['xf_quad'] - h2['xf_quad']) < 1e-5, '%.6f %.6f' % (h1['xf_quad'], h2['xf_quad']))
check('same path: dx=0.025 is biased low against dx=0.0125', 3e-4 < h1['xf_quad'] - ref['xf_quad'] < 6e-4, '%+.5f' % (h1['xf_quad'] - ref['xf_quad']))
check('same path: without control variate dx=0.0125 agrees with the adjusted value', abs(h1['raw_quad'] - h1['xf_quad']) < 2 * h1['se_raw_quad'])
check('control-variate mean at finest step: nonzero on dx=0.025 (z>3), compatible with 0 on dx=0.0125',
      ref['D1'] / ref['se_D1'] > 3 and abs(h1['D1'] / h1['se_D1']) < 2, '%.4f(%.4f) %.4f(%.4f)' % (ref['D1'], ref['se_D1'], h1['D1'], h1['se_D1']))
ind = [get(20, 1.15, 0.0125, 8.0, 201), get(20, 1.15, 0.0125, 10.0, 202), get(20, 1.15, 0.00625, 8.0, 203), get(20, 1.15, 0.00625, 6.0, 204, 1.25e-4)]
x = np.array([r['xf_quad'] for r in ind]); se = np.array([r['se_xf_quad'] for r in ind])
w = 1 / se ** 2; pooled = (w * x).sum() / w.sum(); pse = w.sum() ** -0.5; chi2 = (((x - pooled) / se) ** 2).sum()
check('four independent resolved runs (G=8,10; dx=0.0125,0.00625; h and h/2) are mutually consistent', chi2 < 7.8, 'chi2(3)=%.2f' % chi2)
check('pooled (20,1.15): margin over F_c(k/3) exceeds 20 s.e.', (pooled - fc) / pse > 20, 'pooled %.5f (%.5f), margin %+.5f' % (pooled, pse, pooled - fc))
for r in ind:
    check('finest-step value itself above F_c(k/3) by > 20 s.e. (seed %d)' % r['seed'], (r['xf1'] - fc) / r['se_xf1'] > 20, '%.5f (%.5f)' % (r['xf1'], r['se_xf1']))
    check('monotone in the step: P(4h) < P(2h) < P(h) < extrapolation (seed %d)' % r['seed'], r['xf4'] < r['xf2'] < r['xf1'] < r['xf_quad'])
hh = ind[3]; check('halved time step: extrapolation agrees with the pooled h-runs within 2.5 s.e.',
                   abs(hh['xf_quad'] - x[:3].mean()) < 2.5 * np.hypot(hh['se_xf_quad'], se[:3].mean() / np.sqrt(3)), '%.5f vs %.5f' % (hh['xf_quad'], x[:3].mean()))
for (M, L, seed) in ((30, 1.15, 211), (30, 1.25, 212), (40, 1.2, 213)):
    r = get(M, L, 0.0125, 8.0, seed); z = (r['xf_quad'] - fc) / r['se_xf_quad']
    print('   (M,L)=(%g,%.2f): finest %.5f, extrapolated %.5f (%.5f), margin %+.5f, z=%.1f, V=%.4f' % (M, L, r['xf1'], r['xf_quad'], r['se_xf_quad'], r['xf_quad'] - fc, z, r['V1']))
    check('   extrapolated value above F_c(k/3)', z > 2, 'z=%.1f (finest-step value is below: %s)' % (z, r['xf1'] < fc))
print('ALL PASS' if ok else 'SOME FAIL')
