#!/usr/bin/env python3
"""Verification of joint_mono_comp.tex.

    python3 verify_joint_mono_comp.py          # all checks, recomputes every table (a few minutes)
"""
import glob, json, math, os, random, shutil, subprocess, sys
import numpy as np

os.chdir(os.path.dirname(os.path.abspath(__file__)))
from mpmath import mp, mpf

from jbs_core import Econ
from marginal import parts, mc
from dev import Dev
from desks import GRID, econ, existence_scan
import prop_fine
import mp_sstar

FAIL = []
N_CHECKS = [0]


def check(name, ok, detail=''):
    N_CHECKS[0] += 1
    if not ok:
        FAIL.append(name)
    print(('PASS ' if ok else 'FAIL ') + name + ((' | ' + str(detail)) if detail else ''), flush=True)


# ---------------------------------------------------------------- A. monotonicity
rng = random.Random(194)
worst, count, signs_ok = math.inf, 0, True
while count < 3000:
    a = rng.uniform(0.02, 2); D = math.exp(rng.uniform(math.log(1e-3), math.log(2)))
    nu = rng.choice([0.0, math.exp(rng.uniform(-3, 2))]); V0 = 1 / (2 * a)
    s = rng.uniform(0.02, 0.98) * V0; k = rng.uniform(1e-4, 0.499) * (V0 - s); N = rng.choice([1, 2, 3, 5, 11, 100])
    al2 = math.exp(-2 * a * D); c = math.exp(-nu * D) * al2; io = (1 - al2) * (V0 - s)
    v = lambda ph: math.sqrt(k * (1 - al2 * ph) / (2 * io))
    lo, hi = 0.0, 1.0
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if m < 2 * v(m) else (lo, m)
    F = lambda ph: ph - (1 - ph) / N - 2 * v(ph) - 2 * c / N * ph * (1 - ph) / (1 - c * ph * ph) * (ph - v(ph))
    ph = hi + rng.random() * (0.999999 - hi)
    h = 1e-7 * min(ph - 0, 1 - ph)
    der = (F(ph + h) - F(ph - h)) / (2 * h)
    worst = min(worst, der - (1 - 1 / (2 * N)))
    signs_ok &= F(hi) < 0 < F(1 - 1e-13)
    count += 1
check('A: dD/dphi >= 1 - 1/(2N) on 3000 random points', worst > -1e-5, 'min slack %.3g' % worst)
check('A: endpoint signs of D', signs_ok)
ph = np.linspace(0, 0.99999, 100001)
ok = True
for c in (0.0, 0.3, 0.7, 0.9, 0.99, 1.0):
    h = ph * (1 - ph) / (1 - c * ph ** 2)
    hp = (1 - 2 * ph + c * ph ** 2) / (1 - c * ph ** 2) ** 2
    ok &= bool(np.all(np.maximum(hp, 0) * ph + h <= 0.75 + 1e-12) and np.all(h <= 0.5 + 1e-12))
check('A: the two inequalities of the proof (h <= 1/2, h\' phi + h <= 3/4)', ok)

# ---------------------------------------------------------------- B. s*
o = mp_sstar.run()
mp.dps = 60
check('B: s* = 0.753108905878465567324224512853372', abs(o['s'] - mpf('0.753108905878465567324224512853372')) < mpf('1e-32'))
check('B: golden section agrees to 1e-30', abs(o['s'] - o['s_golden']) < mpf('1e-30'))
check('B: rounded text value correct', abs(o['s'] - mp_sstar.s_text) < mpf('5e-11'))
check('B: audit value off by -1.55e-8', abs((mp_sstar.s_audit - o['s']) + mpf('1.548e-8')) < mpf('1e-10'))
check('B: second order condition', abs(o['W2'] + mpf('0.2840137')) < mpf('1e-6'))
(p, m) = mp_sstar.interval_certificate()
check('B: interval sign change of W\' at s* -+ 1e-20', p[0] > 0 and m[1] < 0)

# ---------------------------------------------------------------- C. marginal values
E = Econ(a=.25, Sig=1, sig=1, D=.1, nu=.5, chi=.02, k=.1, f=.01)
for N in (1, 2, 4):
    s = 0.75
    e, K, Gp, Lm, _ = parts(E, s, N)
    v0 = Dev(E, e, s, s).value()[0]
    h = 1e-5
    up = (Dev(E, e, s, s - h).value()[0] - v0) / h
    dn = (v0 - Dev(E, e, s, s + h).value()[0]) / h
    check('C: N=%d G+ and L against the generic filter/Riccati solver' % N,
          abs(up / Gp - 1) < 1e-4 and abs(dn / Lm - 1) < 1e-4, (up, Gp, dn, Lm))
    check('C: N=%d base value equals equilibrium profit' % N, abs(v0 - e['oper'] / N) < 1e-10)
    for si in (0.3, 0.6):
        check('C: N=%d finer closed form exact at s_i=%.1f' % (N, si),
              abs(prop_fine.fine_value(E, e, s, si) - Dev(E, e, s, si).value()[0]) < 1e-9)
    for si in (0.8, 1.1):
        a, P = prop_fine.coarse_value(E, e, s, si)
        b = Dev(E, e, s, si).value()[0]
        bm = e['beta'] * (N - 1) / N
        sc = Econ(a=.25, Sig=1, sig=1, D=.1, nu=.5, chi=.02, k=.1)
        Pi = sc.al2 * si + sc.Q; Kn = 1 - si / Pi; ai = sc.al * (1 - Kn); d = si - s
        check('C: N=%d coarser formula at s_i=%.1f and error bounds' % (N, si),
              abs(a - max(b, 0)) < 1e-9 and d - bm ** 2 * d ** 2 / (sc.S * (1 - ai ** 2)) - 1e-10 <= P <= d + 1e-10,
              (a, b, P, d))
    if N == 1:
        check('C: N=1 G+ = L = (1-c1)A/Delta', abs(Gp - Lm) < 1e-12)

# ---------------------------------------------------------------- D. frequent batches
for N in (1, 2, 4):
    for s in (0.4, 0.75):
        errs = []
        for D in (1e-2, 1e-3, 1e-4):
            Ed = Econ(a=.25, Sig=1, sig=1, D=D, nu=.5, chi=.02, k=.1)
            e, K, Gp, Lm, _ = parts(Ed, s, N)
            g = e['g']; r = math.sqrt(.2 / g); qh = (1 - .5 * (s + g)) / g; kap = (1 - .5 * s) / s
            XiG = math.sqrt(qh * g) * r / (2 * g)
            M2 = (1 + qh * (1 - 1 / N) + kap * r) / (1 + kap + qh)
            errs.append((abs(Lm / (XiG / N) - 1), abs(Gp / Lm / (M2 / r) ** 2 - 1)))
        check('D: N=%d s=%.2f L -> Xi_G/N and G+/L -> (2M0/r)^2' % (N, s),
              errs[2][0] < 1e-3 and errs[2][1] < 1e-3 and errs[2][0] < errs[1][0] < errs[0][0] and
              ((M2 / r) < 1 - 1e-9 if N > 1 else abs(M2 / r - 1) < 2e-3), errs[2])

# ---------------------------------------------------------------- E. tables
for script in ('tables.py', 'prop1.py', 'prop_fine.py', 'club_fine.py', 'maketables.py'):
    r = subprocess.run([sys.executable, script], capture_output=True, text=True)
    check('E: %s runs' % script, r.returncode == 0, r.stderr[-300:])
    if script == 'maketables.py':
        print(r.stdout)
L = lambda n: json.load(open(n))
opn = [r for r in L('results_desks.json') if r['N']]
mono = [q for r in L('results_prop1.json') for q in r['eq']]
fine = L('results_prop_fine.json')
ends = [r[x] for r in fine for x in ('lo', 'hi') if r[x]['N']]
club = [r for r in L('results_club_coarse.json') if r['N']]
check('E: club rows reproduce 1.017/1.477/2.588',
      (round(min(r['r_VJb'] for r in club), 3), round(float(np.median([r['r_VJb'] for r in club])), 3),
       round(max(r['r_VJb'] for r in club), 3)) == (1.017, 1.477, 2.588))
check('E: club s>s_J and g<g_J at 25 points', len(club) == 25 and all(r['s'] > r['sJ'] and r['g'] < r['VJ'] - r['sJ'] for r in club))
check('E: open desks s>s_J at 25, g<g_J at 23',
      len(opn) == 25 and sum(r['s'] > r['sJ'] for r in opn) == 25 and sum(r['g'] < r['gJ'] for r in opn) == 23)
check('E: open desks u monotone in N', all(r['monotone_u'] for r in L('results_desks.json')))
check('E: own desk N=1, coarse batches, V/Vb within 2e-4', len(mono) == 25 and all(abs(q['rb'] - 1) < 2e-4 for q in mono))
check('E: own desks fine batches s>s_J and g>g_J', len(ends) == 50 and all(q['s'] > q['sJ'] and q['g'] > q['gJ'] for q in ends))
check('E: own desks fine batches no profitable deviation found', max(q['dev_gain'] for q in ends) <= 1e-9,
      max(q['dev_gain'] for q in ends))
check('E: own desks N=1 rb = 1, N>=2 rb in [1.09, 1.27]',
      all(abs(q['rb'] - 1) < 2e-7 if q['N'] == 1 else 1.09 < q['rb'] < 1.27 for q in ends))
hits = existence_scan(Nmax=20, ns=160)
check('E: no symmetric desk equilibrium with N>=2 at Delta=0.1 on the scan', not hits, hits[:3])

# ---------------------------------------------------------------- F. document
sec_tex = '../../../monograph/src/chapters/sec_joint_mono_comp.tex'
source = next((p for p in ('joint_mono_comp.tex', sec_tex) if os.path.exists(p)), None)   # the text is not part of this directory
tex = (open(source).read() if source else '') + open('tables_generated.tex').read()
bad_tokens = ('\u2014', '---', '/' + 'Users/', 'Wa' + 've', 'UNVER' + 'IFIED')
check('F: no em dashes, home paths or process words', all(x not in tex for x in bad_tokens))
if os.path.exists('joint_mono_comp.tex') and shutil.which('pdflatex'):
    for _ in range(2):
        r = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'joint_mono_comp.tex'],
                           capture_output=True, text=True)
    log = open('joint_mono_comp.log', errors='ignore').read()
    check('F: compiles without errors or undefined references', r.returncode == 0 and 'undefined' not in log)
    print('overfull boxes:', log.count('Overfull'))

print('\n%d checks, %d failed %s' % (N_CHECKS[0], len(FAIL), FAIL))
sys.exit(1 if FAIL else 0)
