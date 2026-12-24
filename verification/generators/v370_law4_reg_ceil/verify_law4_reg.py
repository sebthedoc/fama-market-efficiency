"""Numerical checks for law4_reg_ceil.tex.  Single process by default; the two scans
(scanA.py, scanB.py) use a pool of 4 workers and are read from their JSON output.
Usage: python3 verify_law4_reg.py            (checks 1-6, about 6 minutes)"""
import json, os, warnings
import numpy as np
warnings.filterwarnings('ignore')
from lin2 import solve, system
from filt import kernel, run, summarize

OK = []
def check(name, cond, info=''):
    OK.append(bool(cond)); print(('PASS ' if cond else 'FAIL ') + name + ('  ' + info if info else ''), flush=True)

a, Sig, sz, k = 0.25, 1.0, 1.0, 0.1
kap = np.sqrt(2 * k); V0 = Sig / (2 * a); c0 = sz * np.sqrt(Sig)
Fc = lambda kp: c0 * (1 - (2 * kp * V0 ** 2) ** (1 / 3) / V0) ** 1.5
print('F_c(k)=%.4f F_c(2k/pi)=%.4f F_c(k/3)=%.5f' % (Fc(k), Fc(2 * k / np.pi), Fc(k / 3)))

# ---- 1. completing the square behind the Fisher bound (Theorem fisher) ----
rng = np.random.default_rng(1)
def riccati(ell, a_, S, g0, t, n=20000):
    h = t / n; g = g0; gs = [g]
    f = lambda g: S - 2 * a_ * g - ell ** 2 * g * g
    for i in range(n):
        k1 = f(g); k2 = f(g + h * k1 / 2); k3 = f(g + h * k2 / 2); k4 = f(g + h * k3)
        g += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6; gs.append(g)
    return np.array(gs)
worst = 0; best_gap = 1
for trial in range(6):
    ell, a_, S, g0, t = rng.uniform(0.3, 3), rng.uniform(-0.3, 1), rng.uniform(0.5, 2), rng.uniform(0.2, 2), rng.uniform(0.5, 3)
    n = 20000; s = np.linspace(0, t, n + 1); gam = riccati(ell, a_, S, g0, t, n); j = 1 / gam
    # optimal direction kappa' = (S j - a) kappa, kappa_t = 1
    lk = np.concatenate([[0], np.cumsum((S * j[:-1] - a_ + S * j[1:] - a_) / 2 * (t / n))]); kopt = np.exp(lk - lk[-1])
    def cost(kp):
        d = np.gradient(kp, s); f = (d + a_ * kp) ** 2 / S + ell ** 2 * kp ** 2
        return kp[0] ** 2 / g0 + np.sum((f[:-1] + f[1:]) / 2) * (t / n)
    copt = cost(kopt); worst = max(worst, abs(copt - j[-1]) / j[-1])
    for q in range(5):
        pert = kopt + rng.normal() * np.sin(np.pi * s / t) * 0.3 + rng.normal() * (1 - s / t) * 0.3
        best_gap = min(best_gap, cost(pert) - j[-1])
check('1a optimal direction attains 1/gamma_t', worst < 2e-3, 'rel err %.1e' % worst)
check('1b every other direction costs more', best_gap > -1e-6, 'min gap %.2e' % best_gap)

# ---- 2. Fisher information and variance floor along a barrier filter; delayed loop ----
def run_delay(L, M, tau, T, dt, seed, G=6.0, dx=0.025, burn=10.0):
    """Barrier rule against the price quoted tau ago; exact Bayesian price. Returns averages."""
    rng = np.random.default_rng(seed); grid = np.arange(-G, G + dx / 2, dx)
    K, decay, s = kernel(grid, a, Sig, dt)
    pi = np.exp(-grid ** 2 / 1.2); pi /= pi.sum(); mu = rng.normal(0, np.sqrt(0.6))
    nd = int(round(tau / dt)); hist = [float(pi @ grid)] * (nd + 1)
    n = int(T / dt); nb = int(burn / dt); acc = np.zeros(8); m = 0
    for it in range(n):
        p = float(pi @ grid); hist.append(p); ref = hist.pop(0) if nd > 0 else p
        if nd == 0: hist = [p]
        eg = grid - p; rg = grid - ref
        ph = M * np.sign(rg) * np.maximum(np.abs(rg) - L, 0)
        xh = pi @ ph; c = pi @ (ph * eg); v = pi @ (eg * eg)
        if it >= nb:
            f = pi / dx; d = np.gradient(f, dx); J = np.sum(d[f > 1e-12] ** 2 / f[f > 1e-12]) * dx
            acc += (c, c * c, v, pi @ np.abs(ph), J, 1 / J, 0, 0); m += 1
        r = mu - ref; x = M * np.sign(r) * max(abs(r) - L, 0)
        dQ = x * dt + sz * np.sqrt(dt) * rng.standard_normal()
        lw = ph * dQ - ph * ph * dt / 2; pi = K @ (pi * np.exp(lw - lw.max())); pi /= pi.sum()
        mu = mu * decay + s * rng.standard_normal()
    c, c2, v, ax, J, iJ = acc[:6] / m
    return dict(c=c, c2=c2, V=v, Pi=c - kap * ax, J=J, iJ=iJ, D=Sig - 2 * a * v - c2)
M_, L_ = 20.0, 1.1; ell = M_ / sz
gam_inf = (np.sqrt(a * a + ell ** 2 * Sig) - a) / ell ** 2
r0 = run_delay(L_, M_, 0.0, 120.0, 1e-3, 5)
check('2a E J <= 1/gamma_inf for the barrier rule', r0['J'] <= 1 / gam_inf, 'E J=%.3f  1/gamma=%.3f' % (r0['J'], 1 / gam_inf))
check('2b E V >= E[1/J] >= gamma_inf', r0['V'] >= r0['iJ'] >= gam_inf, 'E V=%.4f E[1/J]=%.4f gamma=%.4f' % (r0['V'], r0['iJ'], gam_inf))
lin = run_delay(0.0, 2.0, 0.0, 60.0, 1e-3, 6)       # linear rule: bound attained
g2 = (np.sqrt(a * a + 4 * Sig) - a) / 4
check('2c linear rule attains the bound', abs(lin['J'] * g2 - 1) < 0.02, 'J*gamma=%.4f' % (lin['J'] * g2))
for tau in (0.05, 0.3):
    rd = run_delay(L_, M_, tau, 400.0, 1e-3, 7)
    cV = sz * np.sqrt(max(Sig - 2 * a * rd['V'], 0))
    check('2d delayed loop tau=%.2f: innovations identity and Pi <= m <= c(V)' % tau,
          abs(rd['D']) < 0.05 and rd['Pi'] <= rd['c'] <= cV + 0.01,
          'Pi=%.4f m=%.4f c(V)=%.4f V=%.3f D=%.4f' % (rd['Pi'], rd['c'], cV, rd['V'], rd['D']))

# ---- 3. linearised filter: exact mean, fluctuation constant, mean-square stability ----
print('  Mt      v        r0       q=v r0^2   mu4      kappa2')
tab = {}
for Mt in [0.5, 2, 4, 8, 20, 50, 110, 160]:
    r = solve(1.0, Mt, 60, iters=4000); tab[Mt] = r
    print('%6.1f %.5f %.5f %.5f %.5f %.5f   (mean err %.0e)' % (Mt, r['V'], r['R0'], r['V'] * r['R0'] ** 2, r['m4'], r['varc'], r['err_mean']))
check('3a mean perturbation equals (V-e^2)/2 and c_1 mean equals -V', max(t['err_mean'] for t in tab.values()) < 1e-6 and
      max(abs(t['c1'] + t['V']) for t in tab.values()) < 1e-8)
check('3b kappa2 > 4/45 at every stiffness computed', min(t['varc'] for t in tab.values()) > 4 / 45,
      'min kappa2=%.4f  4/45=%.4f' % (min(t['varc'] for t in tab.values()), 4 / 45))
def msrad(Mt, n=24):
    S = system(1.0, Mt, n); A, N = S['A'], S['N']; I = np.eye(A.shape[0])
    return np.abs(np.linalg.eigvals(-np.linalg.solve(np.kron(A, I) + np.kron(I, A), np.kron(N, N)))).max()
lo, hi = 160.0, 240.0
for i in range(12):
    mid = (lo + hi) / 2
    if msrad(mid) < 1: lo = mid
    else: hi = mid
Mc = (lo + hi) / 2
print('  mean-square radius: Mt=20 %.4f, 110 %.4f, 160 %.4f;  critical stiffness Mt_c = %.1f' % (msrad(20), msrad(110), msrad(160), Mc))
check('3c mean-square stability is lost at a finite stiffness', 180 < Mc < 215, 'Mt_c=%.1f' % Mc)

# ---- 4. second-order expansion against the exact filter at small a ----
def second_order(L, M, a_, kap_):
    r = solve(L, M, 60, iters=4000)          # Sigma = sigma_z = 1
    Ec = 1 - a_ * r['V'] - a_ ** 2 * (r['V1'] + r['V'] ** 2 / 2 + r['varc'] / 2)
    return dict(Ec=Ec, varc=a_ ** 2 * r['varc'], Pi=Ec - kap_ * (r['R0'] + a_ * r['R1']), V=r['V'] + a_ * r['V1'])
a_s = 0.05; L4, M4 = 1.0, 8.0
o = run(L4, M4, a=a_s, T=1500.0, dt=1e-3, sub=(1, 2), seed=3, G=12.0, dx=0.03, nblk=40)
s1, s2 = summarize(o[1], a=a_s), summarize(o[2], a=a_s)
ex = {q: 2 * s1[q] - s2[q] for q in ('c', 'varc', 'V', 'Pi_cv')}
p2 = second_order(L4, M4, a_s, kap)
print('  a=%.2f L=%.1f M=%.0f  filter: Ec=%.4f Var c=%.5f V=%.4f Pi=%.4f | expansion: Ec=%.4f Var c=%.5f V=%.4f Pi=%.4f' % (
    a_s, L4, M4, ex['c'], ex['varc'], ex['V'], ex['Pi_cv'], p2['Ec'], p2['varc'], p2['V'], p2['Pi']))
check('4a Var c of the exact filter matches a^2 kappa2 L^4', abs(ex['varc'] / p2['varc'] - 1) < 0.25, 'ratio %.3f' % (ex['varc'] / p2['varc']))
check('4b surplus matches the second-order expansion', abs(ex['Pi_cv'] - p2['Pi']) < 3e-3, 'diff %.4f' % (ex['Pi_cv'] - p2['Pi']))

# ---- 5. small-a comparison with F_c(k/3) through second order ----
print('  a      best expansion surplus over (L, Mt<=160)   F_c(k/3)    difference')
allneg = True
for a_ in [0.002, 0.005, 0.01, 0.02]:
    V0_ = 1 / (2 * a_); fc = (1 - (2 * (k / 3) * V0_ ** 2) ** (1 / 3) / V0_) ** 1.5
    best = -1
    for Mt in [8, 20, 50, 110, 160]:
        t = tab[Mt]; v, r0_, mu4, k2 = t['V'], t['R0'], t['m4'], t['varc']; r1 = t['R1']
        for L in np.linspace(1.0, 12.0, 1101):
            e = a_ * L * L
            val = 1 - e * v - e * e * (v * v - mu4 / 2 + k2 / 2) - kap / L * (r0_ + e * r1)
            if val > best: best, arg = val, (L, Mt)
    print('  %.3f  %.5f at L=%.2f Mt=%g      %.5f   %+.5f' % (a_, best, arg[0], arg[1], fc, best - fc)); allneg &= best < fc
check('5 expansion: threshold profiles stay below F_c(k/3) for small a', allneg)

# ---- 6. benchmark scans (stored output of scanA.py and scanB.py) ----
if os.path.exists('scanA.json'):
    A = json.load(open('scanA.json')); bestA = max(A, key=lambda r: r['rich'])
    print('  scan A: 24 profiles, best linear extrapolation %.4f at M=%g L=%g' % (bestA['rich'], bestA['M'], bestA['L']))
    check('6a innovations identity in every scan run (|D| < 0.02) and Pi <= c(V)',
          all(abs(r['f']['D']) < 0.02 and r['f']['Pi_cv'] <= np.sqrt(1 - 0.5 * r['f']['V']) for r in A))
for tag in ('main', 'dx'):
    fn = 'scanB_%s.json' % tag
    if os.path.exists(fn):
        for r in json.load(open(fn)):
            print('  scan B[%s] M=%g L=%.2f dx=%g: P(dt)=%.5f P(2dt)=%.5f P(4dt)=%.5f  linear %.5f (%.5f)  quadratic %.5f (%.5f)  minus F_c(k/3): %+.5f' % (
                tag, r['M'], r['L'], r['dx'], r['P1'], r['P2'], r['P4'], r['lin'], r['se_lin'], r['quad'], r['se_quad'], r['quad'] - Fc(k / 3)))
print('%d of %d checks passed' % (sum(OK), len(OK)))
raise SystemExit(0 if all(OK) else 1)
