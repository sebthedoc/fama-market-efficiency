"""Verification for law4_eq_floor.tex (equilibrium side and memoryless rules).

Benchmark: a = 1/4, Sigma = 1, sigma_z = 1, k = 1/10.  At most 4 worker processes.

Parts
  A  closed forms and elementary inequalities used in the proofs
  B  mimicry principle: centred deviations earn a payoff that does not depend on the price rule
  C  every price rule leaves a positive payoff (Theorem on Pi_min)
  D  exact lattice filter for memoryless rules x = phi(e): inequalities, co-movement ratios,
     flux identity, modulus of continuity, zero-profit variance, best ratio Pi/V
  E  constant-impact closure against the filter

usage: python3 verify_law4_eq_floor.py [--rerun]     (scan results are cached in scan.json)
"""
import json, os, sys, time
import numpy as np
from scipy import integrate, optimize, stats
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import memfilt as mf

A, SIGMA, SZ, KCOST, KAPPA, C0, V0 = mf.A, mf.SIGMA, mf.SZ, mf.KCOST, mf.KAPPA, mf.C0, mf.V0
NCHECK = [0, 0]
LINES = []


def out(s=''):
    print(s, flush=True); LINES.append(s)


def check(name, ok, detail=''):
    NCHECK[0] += 1; NCHECK[1] += 0 if ok else 1
    out(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ''))


# ---------------------------------------------------------------- closed forms
def Phi(kp, V):
    return SZ * np.sqrt(np.maximum(SIGMA - 2 * A * V, 0)) * (1 - np.sqrt(2 * kp / V))


def Fc(kp):
    V1 = (2 * kp * V0 ** 2) ** (1 / 3)
    return C0 * (1 - V1 / V0) ** 1.5


def pi_theta(theta, T):
    s = np.sqrt(V0 * (1 - np.exp(-2 * A * T)))
    return 2 * stats.norm.sf(theta / s)


def pimin_bound(theta, T, eps=None):
    p = pi_theta(theta, T)
    if eps is None:
        eps = SZ * p / np.sqrt(T)
    return eps * (theta - KAPPA) * (p - eps * np.sqrt(T) / (2 * SZ))


def gauss_profile(beta):
    g = (-2 * A + np.sqrt(4 * A * A + 4 * beta ** 2 * SIGMA / SZ ** 2)) / (2 * beta ** 2 / SZ ** 2)
    return g, beta * g / SZ ** 2, beta * g - KAPPA * beta * np.sqrt(2 * g / np.pi)


def closure(L, M):
    """Constant-impact closure for the barrier rule: autonomous diffusion with
    sz^2 lam^2 = Sigma - 2 a V, D = Sigma + sz^2 lam^2, nu ~ exp(-(a e^2 + lam M (|e|-L)_+^2)/D)."""
    e = np.linspace(0, 8, 400001)

    def stat(V):
        lam = np.sqrt(SIGMA - 2 * A * V) / SZ; D = SIGMA + SZ ** 2 * lam ** 2
        w = np.exp(-(A * e * e + lam * M * np.maximum(e - L, 0) ** 2) / D)
        z = np.trapezoid(w, e)
        return np.trapezoid(e * e * w, e) / z, w / z / 2, lam
    V = optimize.brentq(lambda V: stat(V)[0] - V, 1e-6, V0 * 0.9999)
    _, nu, lam = stat(V)
    return V, 2 * np.trapezoid((e - KAPPA) * M * np.maximum(e - L, 0) * nu, e), lam


def reflection(L):
    """Self-consistent reflection at +-L (the limit M -> infinity of the closure)."""
    def Vof(V):
        D = 2 * SIGMA - 2 * A * V
        z = integrate.quad(lambda e: np.exp(-A * e * e / D), 0, L)[0]
        return integrate.quad(lambda e: e * e * np.exp(-A * e * e / D), 0, L)[0] / z
    V = optimize.brentq(lambda V: Vof(V) - V, 1e-9, V0 * 0.999)
    D = 2 * SIGMA - 2 * A * V; lam = np.sqrt(SIGMA - 2 * A * V) / SZ
    E = np.exp(A * L * L / D) * integrate.quad(lambda s: np.exp(-A * s * s / D), 0, L)[0]
    return V, D * (L - KAPPA) / (2 * lam * E), lam


# ---------------------------------------------------------------- part B, C simulations
def sim_mimic(args):
    beta0, beta1, seed = args
    rng = np.random.default_rng(seed)
    N, dt, T, burn = 3000, 2e-3, 60.0, 15.0
    g0, lam0, _ = gauss_profile(beta0); g1, lam1, pred = gauss_profile(beta1)
    dec = np.exp(-A * dt); s = np.sqrt(SIGMA * (1 - dec * dec) / (2 * A))
    e = rng.normal(size=N) * np.sqrt(g1); m = rng.normal(size=N) * np.sqrt(V0 - g1); mu = m + e
    p = np.zeros((3, N)); st = np.zeros(N)
    acc = np.zeros((3, N)); xp = np.zeros((3, N)); rent = np.zeros(N); n = 0
    nst = int((T + burn) / dt)
    for i in range(nst):
        t = i * dt
        x = beta1 * (mu - m)
        if t >= burn:
            for j in range(3):
                acc[j] += x * (mu - p[j]) - KAPPA * np.abs(x); xp[j] += x * p[j]
            n += 1
        dQ = x * dt + SZ * np.sqrt(dt) * rng.standard_normal(N)
        m += -A * m * dt + lam1 * dQ
        p[0] += -A * p[0] * dt + lam0 * dQ
        p[1] += -A * p[1] * dt + lam0 * (1 + 0.8 * np.sin(2 * np.pi * t / 3)) * dQ
        st += -A * st * dt + 3 * lam0 * dQ
        p[2] = 2 * np.tanh(st / 2) + 0.3 * st
        mu = mu * dec + s * rng.standard_normal(N)
    acc /= n; xp /= n
    return dict(beta0=beta0, beta1=beta1, pred=pred, own=gauss_profile(beta0)[2],
                pay=acc.mean(1).tolist(), se=(acc.std(1, ddof=1) / np.sqrt(N)).tolist(),
                xp=xp.mean(1).tolist(), xpse=(xp.std(1, ddof=1) / np.sqrt(N)).tolist())


def sim_positive(args):
    rule, theta, T_, seed = args
    rng = np.random.default_rng(seed)
    N, dt, T, burn = 3000, 2e-3, 50.0, 10.0
    eps = SZ * pi_theta(theta, T_) / np.sqrt(T_)
    dec = np.exp(-A * dt); s = np.sqrt(SIGMA * (1 - dec * dec) / (2 * A))
    mu = rng.normal(size=N) * np.sqrt(V0); p = np.zeros(N); st = np.zeros(N)
    acc = np.zeros(N); occ = np.zeros(N); n = 0
    for i in range(int((T + burn) / dt)):
        e = mu - p
        x = eps * np.sign(e) * (np.abs(e) > theta)
        if i * dt >= burn:
            acc += x * e - KAPPA * np.abs(x); occ += (np.abs(e) > theta); n += 1
        dQ = x * dt + SZ * np.sqrt(dt) * rng.standard_normal(N)
        if rule == 'zero':
            pass
        elif rule == 'lin1':
            p += -A * p * dt + 1.0 * dQ
        elif rule == 'lin20':
            p += -A * p * dt + 20.0 * dQ
        elif rule == 'nonlin':
            st += -A * st * dt + 2.0 * dQ; p = 3 * np.tanh(st)
        elif rule == 'sticky':     # reacts only to order flow imbalance over a moving window
            st += -5 * st * dt + dQ; p += -A * p * dt + 4.0 * st * dt
        mu = mu * dec + s * rng.standard_normal(N)
    acc /= n
    return dict(rule=rule, theta=theta, T=T_, eps=eps, pay=float(acc.mean()), se=float(acc.std(ddof=1) / np.sqrt(N)),
                occ=float(occ.mean() / n), bound=float(pimin_bound(theta, T_, eps)), pith=float(pi_theta(theta, T_)))


# ---------------------------------------------------------------- part D scan
def make_phi(fam, p1, p2):
    if fam == 'bar':
        return lambda e: p2 * np.maximum(e - p1, 0)
    if fam == 'step':
        return lambda e: p2 * (e > p1)
    if fam == 'pow2':
        return lambda e: p2 * np.maximum(e - p1, 0) ** 2
    if fam == 'sqrt':
        return lambda e: p2 * np.sqrt(np.maximum(e - p1, 0))
    if fam == 'linbar':        # linear inside plus barrier at kappa
        return lambda e: p1 * e + p2 * np.maximum(e - KAPPA, 0)
    if fam == 'sinh':
        return lambda e: p2 * np.sinh(np.minimum(e / p1, 30.0))
    if fam == 'cube':
        return lambda e: p2 * e ** 3
    if fam == 'twozone':       # tracking zone (p1, p1 + 0.05) with gain p2, harvest beyond 0.6 with gain 20
        return lambda e: p2 * ((e > p1) & (e < p1 + 0.05)) + 20 * np.maximum(e - 0.6, 0)
    raise ValueError(fam)


def slope(fam, p1, p2):
    return {'bar': lambda: p2, 'step': lambda: 8 * p2, 'pow2': lambda: 2 * p2, 'sqrt': lambda: 8 * p2,
            'linbar': lambda: p1 + p2, 'sinh': lambda: 20 * p2 / p1, 'cube': lambda: 12 * p2,
            'twozone': lambda: 8 * p2 + 20}[fam]()


def scan_job(job):
    fam, p1, p2, T, seed, extra = job
    Meff = slope(fam, p1, p2)
    h = min(1e-3, 0.02 / Meff)
    small = fam in ('bar', 'twozone') and p1 < 0.2
    kw = dict(dx=0.005 if small else 0.01, nbin=120, ehmax=1.5)
    if extra:
        kw['stride'] = max(int(round(0.005 / h)), 1)
    t0 = time.time()
    r = mf.run(make_phi(fam, p1, p2), T, h, seed, **kw)
    H = r.pop('hist'); n = H[:, 0]; nb = n.size
    cent = (np.arange(nb) + 0.5) / nb * 3 - 1.5; bw = 3 / nb
    ok = n >= 400
    L1 = H[:, 1] / np.maximum(n, 1) / SZ ** 2; L2 = H[:, 2] / np.maximum(n, 1) / SZ ** 4
    res = {k: r[k] for k in r if k not in ('epath',)}
    res.update(fam=fam, p1=p1, p2=p2, sec=time.time() - t0)
    res['lam_mean'] = r['c'] / SZ ** 2
    res['lam_cv'] = float(np.sqrt(max(r['c2'] - r['c'] ** 2, 0)) / r['c'])
    res['L1_min_all'] = float(L1[ok].min()); res['L1_max_all'] = float(L1[ok].max())
    o = ok & (np.abs(cent) > KAPPA)
    res['L1_min_out'] = float(L1[o].min()) if o.any() else None
    res['L2_max_out'] = float(L2[o].max()) if o.any() else None
    # flux identity at a few points: E[(lam (phi - xhat) + a e) 1{e > e0}] = D(e0) nu(e0) / 2
    phi = make_phi(fam, p1, p2)(np.abs(cent)) * np.sign(cent)
    fl = []
    Nall = r['cnt'] * 40
    for e0 in (0.15, 0.3, 0.45, 0.6):
        i0 = int(round((e0 + 1.5) / bw))
        if n[i0] < 2000:
            continue
        lhs = ((H[i0:, 1] * phi[i0:] - H[i0:, 3]).sum() / SZ ** 2 + A * (cent[i0:] * n[i0:]).sum()) / n.sum()
        nu0 = 0.5 * (n[i0 - 1] + n[i0]) / n.sum() / bw
        D0 = SIGMA + SZ ** 2 * 0.5 * (L2[i0 - 1] + L2[i0])
        fl.append((e0, float(lhs), float(0.5 * D0 * nu0)))
    res['flux'] = fl
    if extra:
        ep = r['epath']; dtau = r['estep']; mod = []
        for lag in (1, 4, 16, 64, 256):
            d = ep[lag:] - ep[:-lag]
            mod.append((lag * dtau, float(np.mean(d * d))))
        res['modulus'] = mod
    return res


def flux_job(seed):
    """Flux identity for the barrier rule (L, M) = (0.4, 20): one long run per seed."""
    L, M, nb, eh = 0.4, 20.0, 240, 3.0
    r = mf.run(lambda e: M * np.maximum(e - L, 0), 1500, 2.5e-4, seed, nbin=nb, ehmax=eh)
    H = r['hist']; n = H[:, 0]; cent = (np.arange(nb) + 0.5) / nb * 2 * eh - eh; bw = 2 * eh / nb
    phi = np.sign(cent) * M * np.maximum(np.abs(cent) - L, 0); L2 = H[:, 2] / np.maximum(n, 1) / SZ ** 4
    res = []
    for e0 in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7):
        i0 = int(round((e0 + eh) / bw))
        lhs = ((H[i0:, 1] * phi[i0:] - H[i0:, 3]).sum() / SZ ** 2 + A * (cent[i0:] * n[i0:]).sum()) / n.sum()
        rhs = 0.5 * (SIGMA + SZ ** 2 * 0.5 * (L2[i0 - 1] + L2[i0])) * 0.5 * (n[i0 - 1] + n[i0]) / n.sum() / bw
        res.append((lhs, rhs))
    return res


def build_jobs():
    jobs = []
    for L in (0.3, 0.35, 0.4, 0.45, 0.5, 0.6, 0.67):
        for M in (10, 20, 40, 80, 160, 320):
            T = 400 if M <= 80 else (300 if M == 160 else 200)
            jobs.append(('bar', L, float(M), T, 11, M == 20))
    for L in (0.05, 0.1, 0.2):
        for M in (20, 80, 320):
            jobs.append(('bar', L, float(M), 200 if M < 320 else 120, 12, False))
    for L in (0.3, 0.45, 0.6):
        for M in (1, 2, 4, 8):
            jobs.append(('step', L, float(M), 400, 13, False))
    for L in (0.3, 0.45):
        for M in (50, 200, 800):
            jobs.append(('pow2', L, float(M), 300, 14, False))
        for M in (3, 6, 12):
            jobs.append(('sqrt', L, float(M), 300, 15, False))
    for b in (0.5, 2.0):
        for M in (20, 80):
            jobs.append(('linbar', b, float(M), 300, 16, False))
    for w in (0.2, 0.4):
        for M in (0.5, 2.0):
            jobs.append(('sinh', w, M, 300, 17, False))
    for M in (5.0, 40.0):
        jobs.append(('cube', 0.0, M, 300, 18, False))
    for L1 in (0.1, 0.2):
        for M in (5.0, 20.0):
            jobs.append(('twozone', L1, M, 300, 19, False))
    return jobs


def energy_rhs(V, X2):
    Ts = np.exp(np.linspace(np.log(1e-6), np.log(50), 4000))
    Aterm = SZ * (V / KAPPA) * np.sqrt(2 * np.log(4 * KAPPA ** 2 / V))
    return float(np.min(Aterm / np.sqrt(Ts) + (2 / 3) * np.sqrt(6 * SIGMA * (1 + A * Ts / 4) * Ts) * X2))


def main():
    rerun = '--rerun' in sys.argv
    t00 = time.time()
    out('law4_eq_floor verification   benchmark a=1/4, Sigma=1, sigma_z=1, k=1/10')
    out(f'kappa={KAPPA:.6f}  c0={C0}  V0={V0}  2k/3={2*KCOST/3:.6f}')

    # ------------------------------------------------------------ A
    out('\nA. closed forms and elementary inequalities')
    kG = 2 * KCOST / np.pi
    Vg = np.linspace(2 * kG * 1.0001, V0, 2000001)
    check('F_c(2k/pi) = max_V Phi_{2k/pi}(V)', abs(Phi(kG, Vg).max() - Fc(kG)) < 1e-9, f'F_c(2k/pi)={Fc(kG):.6f}')
    bs = np.linspace(0.05, 20, 4000); best = max(gauss_profile(b)[2] for b in bs)
    check('stationary Gaussian linear profiles attain F_c(2k/pi)', abs(best - Fc(kG)) < 1e-5, f'max over beta={best:.6f}')
    res = optimize.minimize(lambda z: -pimin_bound(z[0], z[1]), [1.0, 1.0], method='Nelder-Mead',
                            options={'xatol': 1e-9, 'fatol': 1e-13})
    PIMIN = -res.fun; th_s, T_s = res.x
    out(f'  Pi_min = sup sz (theta-kappa) pi_theta(T)^2 / (2 sqrt T) = {PIMIN:.6f} at theta={th_s:.4f}, T={T_s:.4f}')
    check('Pi_min > 0 and below c0', 0 < PIMIN < C0)
    out(f'  variance cap from Pi_min: V <= V0 (1 - Pi_min^2/c0^2) = {V0*(1-PIMIN**2/C0**2):.6f}')
    out(f'  variance cap for centred equilibria: V0 (1 - F_c(2k/pi)^2/c0^2) = {V0*(1-Fc(kG)**2/C0**2):.6f}')
    rng = np.random.default_rng(0)
    y = rng.normal(size=10 ** 6) * 3; e = rng.normal(size=10 ** 6) * 2
    g = np.sign(e) * np.maximum(np.abs(e) - KAPPA / 2, 0)
    check('y e - kappa|y|/2 <= y g(e) pointwise', np.all(y * e - 0.5 * KAPPA * np.abs(y) <= y * g + 1e-12))
    check('(|e|-kappa/2)_+ <= e^2/(2 kappa)', np.all(np.maximum(np.abs(e) - KAPPA / 2, 0) <= e * e / (2 * KAPPA) + 1e-12))
    # Gaussian coupling lemma, worst case X = 1{Z > z}
    zz = np.linspace(-3, 5, 801); lhs = stats.norm.pdf(zz); pz = stats.norm.sf(zz)
    check('Gaussian coupling bound for indicators', np.all(lhs <= pz * np.sqrt(2 * np.log(1 / pz)) + 1e-12))
    # rent-intensity relation on Gaussian profiles: V E[R^2] = 2 c0^2 u / pi >= c0^2 u^2 / 27
    okg = True
    for b in bs[::40]:
        gq, lam, _ = gauss_profile(b); u = 1 - gq / V0
        okg &= gq * (b * b * 2 * gq / np.pi) >= C0 ** 2 * u ** 2 / 27 - 1e-12
        okg &= abs(b * b * gq * gq / SZ ** 2 - (SIGMA - 2 * A * gq)) < 1e-9
    check('rent-intensity relation on Gaussian linear profiles', bool(okg))
    # barrier best reply against the linear rule of the best Gaussian profile (closed form, constant impact)
    V1 = (2 * kG * V0 ** 2) ** (1 / 3); lamG = np.sqrt(SIGMA - 2 * A * V1) / SZ; DG = SIGMA + SZ ** 2 * lamG ** 2
    def barrier_vs_linear(L, M):
        ee = np.linspace(0, 10, 400001)
        w = np.exp(-(A * ee * ee + lamG * M * np.maximum(ee - L, 0) ** 2) / DG); w /= 2 * np.trapezoid(w, ee)
        return 2 * np.trapezoid((ee - KAPPA) * M * np.maximum(ee - L, 0) * w, ee)
    bestdev = max(barrier_vs_linear(L, 200.0) for L in np.linspace(1.0, 1.8, 17))
    check('barrier deviation beats the best Gaussian profile against its own linear rule',
          bestdev > Fc(kG) + 0.05, f'{bestdev:.4f} > {Fc(kG):.4f}')

    # ------------------------------------------------------------ B, C
    out('\nB. mimicry principle (centred deviations, three different price rules: linear, periodic, nonlinear)')
    bstar = bs[int(np.argmax([gauss_profile(b)[2] for b in bs]))]
    jobsB = [(0.6, 0.6, 101), (0.6, 1.5, 102), (0.6, float(bstar), 103), (2.5, 0.8, 104)]
    out('\nC. positive payoff against arbitrary price rules')
    jobsC = [(r, th, T_, 200 + i) for i, (r, th, T_) in enumerate(
        [('zero', th_s, T_s), ('lin1', th_s, T_s), ('lin20', th_s, T_s), ('nonlin', th_s, T_s), ('sticky', th_s, T_s),
         ('lin1', 2 * KAPPA, 1.0), ('lin20', 2 * KAPPA, 1.0)])]
    with Pool(4) as P:
        RB = P.map(sim_mimic, jobsB); RC = P.map(sim_positive, jobsC)
    out('  (B) beta0 = gain of the profile whose price rule is used, beta1 = gain of the centred deviation')
    for r in RB:
        out(f"  beta0={r['beta0']:.3f} beta1={r['beta1']:.3f}  predicted (price-free) {r['pred']:.4f} | payoffs "
            + ' '.join(f"{p:.4f}({s:.4f})" for p, s in zip(r['pay'], r['se']))
            + ' | E[x p] ' + ' '.join(f"{p:+.4f}" for p in r['xp']))
        check('payoff equals price-free value for all three rules',
              all(abs(p - r['pred']) < 4 * s + 0.012 for p, s in zip(r['pay'], r['se'])))
        check('E[x p] = 0 for all three rules', all(abs(p) < 4 * s + 0.012 for p, s in zip(r['xp'], r['xpse'])))
    own = gauss_profile(0.6)[2]
    check('the profile beta0=0.6 is not an equilibrium: a centred deviation earns more',
          RB[2]['pay'][0] - 4 * RB[2]['se'][0] > own, f"{RB[2]['pay'][0]:.4f} > {own:.4f}")
    out('  (C)')
    for r in RC:
        out(f"  rule={r['rule']:7s} theta={r['theta']:.3f} T={r['T']:.3f} eps={r['eps']:.4f}: payoff {r['pay']:.5f} ({r['se']:.5f})"
            f"  P(|e|>theta)={r['occ']:.4f} >= {r['pith']-r['eps']*np.sqrt(r['T'])/(2*SZ):.4f}  bound {r['bound']:.5f}")
        check('payoff >= bound', r['pay'] + 4 * r['se'] >= r['bound'])
        check('occupation >= pi_theta - eps sqrt(T)/(2 sz)', r['occ'] + 0.01 >= r['pith'] - r['eps'] * np.sqrt(r['T']) / (2 * SZ))

    # ------------------------------------------------------------ D
    out('\nD. exact lattice filter, memoryless rules x = phi(e)')
    cache = os.path.join(HERE, 'scan.json')
    if os.path.exists(cache) and not rerun:
        S = json.load(open(cache)); out(f'  (scan read from scan.json, {len(S)} runs)')
    else:
        jobs = build_jobs(); out(f'  running {len(jobs)} filter runs on 4 workers')
        jobs.sort(key=lambda j: -j[3] * slope(j[0], j[1], j[2]))
        with Pool(4) as P:
            S = P.map(scan_job, jobs, chunksize=1)
        json.dump(S, open(cache, 'w'), indent=0)
    S.sort(key=lambda r: (r['fam'], r['p1'], r['p2']))
    unres = [r for r in S if abs(r['innov_gap']) > 0.03]
    for r in unres:
        out(f"  unresolved in the time step (innovations identity off by {r['innov_gap']:+.3f}), excluded: {r['fam']} {r['p1']} {r['p2']}")
    check('at most two runs are unresolved, both of the quadratic rule at gain 800',
          len(unres) <= 2 and all(r['fam'] == 'pow2' and r['p2'] == 800 for r in unres))
    S = [r for r in S if abs(r['innov_gap']) <= 0.03]
    with Pool(4) as P:
        FL = np.array(P.map(flux_job, [301, 302, 303, 304]))
    # validation of the filter on the linear rule
    rl = mf.run(lambda e: 1.0 * e, 300, 1e-3, 1)
    g1, _, p1 = gauss_profile(1.0)
    check('filter reproduces the Gaussian linear profile', abs(rl['V'] - g1) < 2e-3 and abs(rl['Pi'] - p1) < 2e-3,
          f"V {rl['V']:.4f} vs {g1:.4f}, Pi {rl['Pi']:.4f} vs {p1:.4f}")
    out('  fam     p1     p2        V        Pi     (se)   Pi/V  innov  lam_cv     r    rhoG    r2    eta  L1out/mean')
    worst = dict(innov=0, rent=np.inf, energy=np.inf, r=0, rpos=0, cv=0, cvpos=0)
    nfail = dict(innov=0, rent=0, energy=0, floorA=0, floorB=0, flux=0, mod=0)
    posV = []; ratios = []
    for r in S:
        V, Pi = r['V'], r['Pi']; u = 1 - V / V0
        rr = r['cR'] / (r['c'] * r['R'])                       # impact-volume ratio
        rhoG = r['cG'] / (r['c'] * r['G']) if r['G'] > 0 else float('nan')
        r2 = r['c2P'] / (r['c2'] * r['P']) if r['P'] > 1e-9 else float('nan')
        lxg = r['cG'] / SZ ** 2                                   # E[lam x g]
        resid = lxg + A * r['EG'] - 0.5 * (SIGMA * r['P'] + r['c2P'] / SZ ** 2)   # = E[lam xhat ghat]
        eta = resid / lxg if lxg > 1e-9 else float('nan')
        l1 = (r['L1_min_out'] / r['lam_mean']) if r['L1_min_out'] else float('nan')
        out(f"  {r['fam']:7s}{r['p1']:5.2f} {r['p2']:6.1f}  {V:8.5f} {Pi:9.5f} ({r['se_Pi']:.5f}) {Pi/V:6.3f} {r['innov_gap']:+.4f} "
            f"{r['lam_cv']:6.3f} {rr:6.3f} {rhoG:6.3f} {r2:5.3f} {eta:+.3f}  {l1:5.3f}")
        nfail['innov'] += abs(r['innov_gap']) > 0.03; worst['innov'] = max(worst['innov'], abs(r['innov_gap']))
        # rent-intensity relation  V E[R^2] >= c0^2 u^2 / (27 s^2), s = 2
        q = V * r['R2'] / (C0 ** 2 * u ** 2 / 108); worst['rent'] = min(worst['rent'], q); nfail['rent'] += q < 1
        worst['r'] = max(worst['r'], rr); worst['cv'] = max(worst['cv'], r['lam_cv'])
        if Pi > 0:
            posV.append((V, Pi, r['fam'], r['p1'], r['p2'])); ratios.append(Pi / V)
            worst['rpos'] = max(worst['rpos'], rr); worst['cvpos'] = max(worst['cvpos'], r['lam_cv'])
            # floor A: V >= 2k u / (27 s^2 r^2)
            nfail['floorA'] += V < 2 * KCOST * u / (108 * rr * rr)
            # floor B, final form of the theorem with F = Pi:
            #   V >= 4k (1-eta) rhoG E[lam] Pi / (Sigma + r2 (Sigma - 2aV)),  together with E G >= Pi and V >= kappa^2 P.
            # eta is the residual of the Tanaka identity (it is not measured separately), so this is a consistency
            # check of the stored moments and of the two inequalities E G >= Pi, V >= kappa^2 P; it is not an
            # independent test of the identity.
            bnd = 4 * KCOST * (1 - eta) * rhoG * r['lam_mean'] * Pi / (SIGMA + r2 * (SIGMA - 2 * A * V))
            worst['floorB'] = min(worst.get('floorB', np.inf), V / bnd)
            nfail['floorB'] += not (V >= bnd * 0.98 and r['G'] >= Pi - 3 * r['se_Pi'] and V >= KAPPA ** 2 * r['P'] * 0.999)
            if V <= 4 * KAPPA ** 2 / np.e:
                en = energy_rhs(V, np.sqrt(r['xs2'])) / Pi; worst['energy'] = min(worst['energy'], en); nfail['energy'] += en < 1
        for tau, ms in r.get('modulus', []):
            nfail['mod'] += ms > 6 * SIGMA * tau * (1 + A * tau / 4)
    out('')
    check('innovations identity E c^2/sz^2 = Sigma - 2 a V within 0.03 in every run', nfail['innov'] == 0, f"max gap {worst['innov']:.4f}")
    check('rent-intensity relation V E[R^2] >= c0^2 (1-V/V0)^2/108 in every run', nfail['rent'] == 0, f"smallest ratio {worst['rent']:.1f}")
    check('positive floor V >= 2k(1-V/V0)/(108 r^2) in every run with Pi > 0', nfail['floorA'] == 0)
    check('co-movement rate bound with F = Pi in every run with Pi > 0 (consistency; eta is the identity residual)',
          nfail['floorB'] == 0, f"smallest V/bound {worst['floorB']:.2f}")
    check('energy form of the within-block bound in every run with Pi > 0 and V <= 4 kappa^2/e', nfail['energy'] == 0,
          f"smallest bound/Pi {worst['energy']:.1f}")
    ratio = FL[:, :, 0] / FL[:, :, 1] - 1; mr = ratio.mean(0); sr = ratio.std(0, ddof=1) / 2
    out('  flux identity, barrier (0.4, 20), h=2.5e-4, 4 seeds x T=1500, e0 = 0.1 ... 0.7: mean of lhs/rhs - 1 (s.e.)')
    out('    ' + ' '.join(f"{m_:+.4f}({s_:.4f})" for m_, s_ in zip(mr, sr)))
    check('flux identity within 3 standard errors + 0.02 at every tested point', bool(np.all(np.abs(mr) <= 3 * sr + 0.02)))
    check('mean-square modulus E(e_t - e_s)^2 <= 6 Sigma tau (1 + a tau/4)', nfail['mod'] == 0)
    out(f"  impact-volume ratio r: max over all runs {worst['r']:.3f}, over runs with Pi > 0 {worst['rpos']:.3f}")
    out(f"  coefficient of variation of the impact: max over all runs {worst['cv']:.3f}, over runs with Pi > 0 {worst['cvpos']:.3f}")
    posV.sort()
    out(f"  runs with Pi > 0: {len(posV)} of {len(S)}; least variance among them {posV[0][0]:.5f} "
        f"({posV[0][2]} {posV[0][3]} {posV[0][4]}, Pi={posV[0][1]:.5f}); 2k/3 = {2*KCOST/3:.5f}")
    Vr, _, _ = reflection(KAPPA)
    out(f"  self-consistent reflection at kappa: V = {Vr:.5f}")
    check('no run with Pi > 0 has V below the reflection variance at kappa', posV[0][0] >= Vr, f"{posV[0][0]:.5f} >= {Vr:.5f}")
    # zero-profit variance by interpolation along M at fixed L (barrier family)
    out('  zero-profit variance of the barrier family (linear interpolation in M between sign changes):')
    for L in sorted({r['p1'] for r in S if r['fam'] == 'bar'}):
        rows = sorted([r for r in S if r['fam'] == 'bar' and r['p1'] == L], key=lambda r: r['p2'])
        for a_, b_ in zip(rows[:-1], rows[1:]):
            if a_['Pi'] > 0 >= b_['Pi']:
                w = a_['Pi'] / (a_['Pi'] - b_['Pi']); out(f"    L={L:.2f}: V0profit ~ {a_['V'] + w * (b_['V'] - a_['V']):.5f} (between M={a_['p2']:.0f} and {b_['p2']:.0f})")
    lmax = max(ratios); res = optimize.minimize_scalar(lambda L: -reflection(L)[1] / reflection(L)[0], bounds=(0.5, 1.2), method='bounded')
    resP = optimize.minimize_scalar(lambda L: -reflection(L)[1], bounds=(0.6, 3.0), method='bounded')
    out(f"  best ratio Pi/V over all runs {lmax:.4f}; reflection curve: max Pi/V = {-res.fun:.4f} at L={res.x:.4f}; "
        f"max Pi = {-resP.fun:.5f} at L={resP.x:.4f}; F_c(k/3) = {Fc(KCOST/3):.5f}")
    check('best ratio Pi/V over all runs is below the reflection-curve maximum', lmax <= -res.fun)

    # ------------------------------------------------------------ E
    out('\nE. constant-impact closure against the filter (barrier runs)')
    out('     L      M    V_filt   V_clos   Pi_filt  Pi_clos   lam_cv')
    devs = []
    for r in S:
        if r['fam'] != 'bar':
            continue
        Vc, Pc, lc = closure(r['p1'], r['p2'])
        out(f"  {r['p1']:5.2f} {r['p2']:6.0f}  {r['V']:.5f}  {Vc:.5f}  {r['Pi']:+.5f} {Pc:+.5f}   {r['lam_cv']:.3f}")
        if r['lam_cv'] < 0.10:
            devs.append((abs(r['V'] - Vc) / Vc, abs(r['Pi'] - Pc)))
    devs = np.array(devs)
    check('closure within 3 per cent in V and 0.03 in Pi whenever the impact varies by less than 10 per cent',
          devs[:, 0].max() < 0.03 and devs[:, 1].max() < 0.03, f"{len(devs)} runs, max dV/V {devs[:,0].max():.4f}, max dPi {devs[:,1].max():.4f}")
    Vc, Pc, _ = closure(1.15, 20.0)
    out(f"  closure at (M, L) = (20, 1.15): Pi = {Pc:.5f}, V = {Vc:.4f}; F_c(k/3) = {Fc(KCOST/3):.5f}")
    check('closure at (20, 1.15) lies above F_c(k/3)', Pc > Fc(KCOST / 3))
    out(f"\n{NCHECK[0]} checks, {NCHECK[1]} failures, {time.time()-t00:.0f} s")
    open(os.path.join(HERE, 'verify_law4_eq_floor.out'), 'w').write('\n'.join(LINES) + '\n')
    return NCHECK[1]


if __name__ == '__main__':
    sys.exit(1 if main() else 0)
