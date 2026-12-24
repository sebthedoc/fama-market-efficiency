#!/usr/bin/env python3
"""Verification suite for joint_budget_solved.tex.

Solves one benchmark equilibrium with research cost chi, capacity rent k,
fixed charge f and free entry in the batch economy with a deadline, compares it
with the solvency floors of the same economy on a (chi, k, sigma) grid, and
tests the embedding of the deadline lot (Law III) in the same recursion.

Run:  python3 verify_joint_solved.py            (all sections)
      python3 verify_joint_solved.py A C        (selected sections)
Writes results.json and tables_generated.tex next to this file.
"""
import sys, os, json, math, time
import numpy as np
from scipy.optimize import brentq, minimize_scalar
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from jbs_core import Econ, Transition

CHECKS = []
RES = {}
TEX = []


def check(name, ok, detail=''):
    CHECKS.append((name, bool(ok)))
    print(('PASS ' if ok else 'FAIL ') + name + ((' | ' + detail) if detail else ''), flush=True)


BM = dict(a=0.25, Sig=1.0, sig=1.0, D=0.1, nu=0.5, chi=0.02, k=0.1, f=0.01)


# --------------------------------------------------------------------------
# A. the benchmark equilibrium, residuals in 50-digit arithmetic
# --------------------------------------------------------------------------
def mp_model(P, N):
    """Returns functions of the stationary equilibrium in mpmath arithmetic."""
    a, Sig, sig, D, nu, chi, k = [mp.mpf(str(P[x])) for x in ('a', 'Sig', 'sig', 'D', 'nu', 'chi', 'k')]
    al2 = mp.e ** (-2 * a * D)
    Q = Sig * (1 - al2) / (2 * a)
    S = sig ** 2 * D
    q = mp.e ** (-nu * D)
    c1 = q * al2

    def iota(s): return al2 * s + Q - s
    def rho(s): return (Q - (1 - al2) * s) / (D * s * (al2 * s + Q))

    def gapres(g, s):
        gam = al2 * g + iota(s)
        phi = g / gam
        y = 1 - phi
        vr = mp.sqrt(k / (2 * gam))
        return 1 - y * (N + 1) / mp.mpf(N) - 2 * vr - 2 * c1 * phi * (y / N) * (phi - vr) / (1 - c1 * phi ** 2)

    def gsol(s, g0):
        return mp.findroot(lambda g: gapres(g, s), g0)

    def objects(g, s):
        gam = al2 * g + iota(s)
        phi = g / gam
        y = 1 - phi
        vr = mp.sqrt(k / (2 * gam))
        beta = mp.sqrt(S * (gam - g) / (gam * g))
        lam = y / beta
        bi = beta / N
        tau = vr / bi
        T = 1 / (2 * tau * D)
        th = 1 - lam * beta * (N - 1) / mp.mpf(N)
        A = bi * (phi - vr) / (1 - c1 * phi ** 2)
        m = beta * g / D
        oper = m * (1 - mp.sqrt(2 * k * gam) / g)
        return dict(gam=gam, phi=phi, y=y, vr=vr, beta=beta, lam=lam, bi=bi, tau=tau, T=T, th=th,
                    A=A, m=m, oper=oper, W=oper - chi * rho(s), R=rho(s), V=s + g)

    def Wfun(s, g0):
        g = gsol(s, g0)
        return objects(g, s)['W']

    def ricc(tau, lam, th):
        b = lam + tau - c1 * tau * th ** 2
        return th ** 2 / (2 * (b + mp.sqrt(b * b - c1 * lam ** 2 * th ** 2)))

    return dict(al2=al2, Q=Q, S=S, q=q, c1=c1, D=D, k=k, chi=chi, sig=sig, iota=iota, rho=rho,
                gapres=gapres, gsol=gsol, objects=objects, Wfun=Wfun, ricc=ricc)


def section_A():
    print('\n== A. benchmark equilibrium ==')
    E = Econ(**BM)
    ent = E.entry()
    N, s0, e0 = ent['N'], ent['s'], ent['eq']
    mp.mp.dps = 50
    M = mp_model(BM, N)
    # club first-order condition in high precision
    s = mp.findroot(lambda x: mp.diff(lambda t: M['Wfun'](t, e0['g']), x), mp.mpf(s0))
    g = M['gsol'](s, e0['g'])
    o = M['objects'](g, s)
    c1, D, S, k = M['c1'], M['D'], M['S'], M['k']
    r_gap = abs(M['gapres'](g, s))
    # Bayes: Kalman gain and stationary variance
    r_gain = abs(o['lam'] - o['beta'] * o['gam'] / (o['beta'] ** 2 * o['gam'] + S))
    r_var = abs(g - ((1 - o['lam'] * o['beta']) ** 2 * o['gam'] + o['lam'] ** 2 * S))
    # insider: Riccati root, slope, capacity
    A_r = M['ricc'](o['tau'], o['lam'], o['th'])
    z_r = o['th'] * (1 - 2 * c1 * o['lam'] * A_r) / (2 * (o['lam'] + o['tau'] - c1 * o['lam'] ** 2 * A_r))
    r_ric = abs(A_r - o['A'])
    r_slope = abs(z_r - o['bi'])
    Gam = o['gam'] * (1 - c1 * o['phi'] ** 2)
    pay = lambda T: M['ricc'](1 / (2 * T * D), o['lam'], o['th']) * Gam / D - k * T
    r_cap = abs(mp.diff(pay, o['T']))
    r_club = abs(mp.diff(lambda t: M['Wfun'](t, g), s))
    d2W = mp.diff(lambda t: M['Wfun'](t, g), s, 2)
    # identity with the solvency surface
    V = o['V']
    H = (M['Q'] - (1 - M['al2']) * V) / D
    Psi = M['sig'] * mp.sqrt(H) * (mp.sqrt(g / (g + D * H)) - mp.sqrt(2 * k / g)) - M['chi'] * o['R']
    r_psi = abs(Psi - o['W'])
    for nm, r in (('gap equation', r_gap), ('Kalman gain', r_gain), ('stationary gap variance', r_var),
                  ('Riccati value coefficient', r_ric), ('best-response slope', r_slope),
                  ('capacity first-order condition', r_cap), ('club first-order condition', r_club),
                  ('surface identity Pi+Nf = Psi_Delta', r_psi)):
        check('A: residual %s < 1e-50' % nm, r < mp.mpf('1e-50'), mp.nstr(r, 3))
    check('A: club second-order condition', d2W < 0, mp.nstr(d2W, 6))
    u = o['W'] / N
    check('A: entry condition u_N >= f > u_{N+1}', u >= BM['f'] > ent['u_next'],
          'u_N=%s u_N+1=%.6g' % (mp.nstr(u, 8), ent['u_next']))
    # global optimality of (slope, capacity) inside the linear class, float64
    e = E.eq(float(s), N)
    star = E.lin_payoff(e['bi'], e['T'], e)
    zs = np.linspace(0, 6 * e['bi'], 241)
    Ts = np.exp(np.linspace(math.log(e['T'] / 200), math.log(e['T'] * 200), 241))
    best = max(E.lin_payoff(z, T, e) for z in zs for T in Ts)
    check('A: no profitable linear deviation on a 241x241 (slope, capacity) grid', best <= star + 1e-12,
          'max dev %.12g, eq %.12g' % (best, star))
    check('A: equilibrium payoff equals Riccati value', abs(star - E.dev_payoff(e['T'], e)) < 1e-13)
    # concavity of the capacity value
    vals = np.array([E.dev_payoff(T, e) for T in Ts])
    lt = np.log(Ts)
    Tu = np.linspace(e['T'] / 50, e['T'] * 50, 2001)
    vu = np.array([E.dev_payoff(T, e) for T in Tu])
    check('A: deviation value concave in capacity (2001-point second differences)',
          np.all(np.diff(vu, 2) < 1e-13), 'max 2nd diff %.3g' % np.max(np.diff(vu, 2)))
    # Monte Carlo of the equilibrium path
    rng = np.random.default_rng(20261223)
    n = 4_000_000
    al, Q, Sn = E.al, E.Q, E.S
    sf = float(s)
    io = E.iota(sf)
    # exact joint simulation of (mu - muhat) is not needed: e = (mu-muhat) + w with independent parts
    xi = rng.normal(0, math.sqrt(io), n)
    uu = rng.normal(0, math.sqrt(Sn), n)
    w = np.empty(n)
    wm = np.empty(n)
    cur = rng.normal(0, math.sqrt(e['g']))
    lam, beta = e['lam'], e['beta']
    for t in range(n):
        pre = al * cur + xi[t]
        wm[t] = pre
        cur = pre * (1 - lam * beta) - lam * uu[t]
        w[t] = cur
    g_mc = np.mean(w * w)
    m_mc = np.mean(beta * wm * w) / E.D
    # market-maker consistency: regression slope of pre-trade gap on order flow
    flow = beta * wm + uu
    lam_mc = np.mean(wm * flow) / np.mean(flow * flow)
    check('A: Monte Carlo gap variance', abs(g_mc - e['g']) < 5e-3 * e['g'], '%.6f vs %.6f' % (g_mc, e['g']))
    check('A: Monte Carlo revenue rate', abs(m_mc - e['m']) < 5e-3 * e['m'], '%.6f vs %.6f' % (m_mc, e['m']))
    check('A: Monte Carlo price impact (projection of gap on flow)', abs(lam_mc - lam) < 5e-3 * lam,
          '%.6f vs %.6f' % (lam_mc, lam))
    # floors at the benchmark
    F = N * BM['f']
    Fb = float(o['W'])
    fl = dict(VJ_F=E.floor(F), VJ_bind=E.floor(Fb), VI=E.floor(F, k=0.0), VIV=E.floor(F, chi=0.0))
    check('A: equilibrium error above the joint floor at F = N f', float(V) > fl['VJ_F'])
    check('A: equilibrium error above the joint floor at the binding charge N u_N', float(V) > fl['VJ_bind'] - 1e-9)
    check('A: joint floor above sum of single-cost floors (benchmark)', fl['VJ_F'] > fl['VI'] + fl['VIV'])
    RES['A'] = dict(N=N, s=mp.nstr(s, 30), g=mp.nstr(g, 30), V=mp.nstr(V, 30), u=mp.nstr(u, 20),
                    rho=mp.nstr(o['R'], 20), lam=mp.nstr(o['lam'], 20), beta=mp.nstr(o['beta'], 20),
                    T_i=mp.nstr(o['T'], 20), m=mp.nstr(o['m'], 20), oper=mp.nstr(o['oper'], 20),
                    W=mp.nstr(o['W'], 20), u_next=ent['u_next'], floors=fl,
                    table=[(t[0], t[1], t[3]['g'], t[3]['V'], t[2]) for t in ent['table']],
                    residuals={k_: mp.nstr(v, 3) for k_, v in dict(gap=r_gap, gain=r_gain, var=r_var, riccati=r_ric,
                               slope=r_slope, capacity=r_cap, club=r_club, surface=r_psi).items()})
    print(json.dumps(RES['A'], indent=1))
    mp.mp.dps = 15


# --------------------------------------------------------------------------
# B. grid in (chi, k, sigma): equilibrium against the floors
# --------------------------------------------------------------------------
def grid_point(chi, k, sig, f=BM['f'], D=BM['D'], nu=BM['nu']):
    E = Econ(a=BM['a'], Sig=BM['Sig'], sig=sig, D=D, nu=nu, chi=chi, k=k, f=f)
    ent = E.entry()
    if ent['N'] == 0:
        return dict(chi=chi, k=k, sig=sig, N=0)
    N, s, e, u = ent['N'], ent['s'], ent['eq'], ent['u']
    F, Fb = N * f, N * u
    VJ, VJb = E.floor(F), E.floor(Fb)
    VI, VIV = E.floor(F, k=0.0), E.floor(F, chi=0.0)
    VJ1 = E.floor(f)
    V = e['V']
    # the floor point (for the rent at the floor)
    H = E.Hrate(VJ)
    sJ = minimize_scalar(lambda x: -(E.Xi(VJ - x, H) - chi * E.rho(x)), bounds=(1e-9, VJ - 2 * k),
                         method='bounded', options=dict(xatol=1e-13)).x
    rent_floor = F + chi * E.rho(sJ)
    bills = F + chi * e['R']
    lawI = s + 2 * (F + chi * e['R'] + k * e['Ttot']) / e['Ttot']
    return dict(chi=chi, k=k, sig=sig, N=N, s=s, g=e['g'], V=V, u=u, rent=e['oper'], R=e['R'],
                VJ=VJ, VJb=VJb, VI=VI, VIV=VIV, VJ1=VJ1, sJ=sJ, rent_floor=rent_floor, bills=bills,
                lawI=lawI, Ge=e['Ge'], condM=bool(E.condM(V, s)),
                r_VJ=V / VJ, r_VJb=V / VJb, r_sum=V / (VI + VIV), r_VI=V / VI, r_VIV=V / VIV,
                r_II=V / s, r_lawI=V / lawI, r_rent=e['oper'] / bills, r_rent_floor=e['oper'] / rent_floor,
                psi_gap=abs(E.Xi(e['g'], e['H']) - chi * e['R'] - e['W']) if E.condM(V, s) else None,
                xi_slack=E.Xi(e['g'], e['H']) - chi * e['R'] - e['W'])


def section_B():
    print('\n== B. grid ==')
    chis, ks, sigs = (0.005, 0.02, 0.08), (0.02, 0.1, 0.3), (0.5, 1.0, 2.0)
    rows = []
    for sig in sigs:
        for k in ks:
            for chi in chis:
                t = time.time()
                r = grid_point(chi, k, sig)
                rows.append(r)
                if r['N']:
                    print('sig=%.1f k=%.2f chi=%.3f N=%d s=%.4f g=%.4f V=%.4f | VJ=%.4f VJb=%.4f VI=%.4f VIV=%.4f | '
                          'V/VJ=%.3f V/VJb=%.3f V/(VI+VIV)=%.3f rent/bills=%.3f rent/rent_floor=%.3f  (%.1fs)'
                          % (sig, k, chi, r['N'], r['s'], r['g'], r['V'], r['VJ'], r['VJb'], r['VI'], r['VIV'],
                             r['r_VJ'], r['r_VJb'], r['r_sum'], r['r_rent'], r['r_rent_floor'], time.time() - t),
                          flush=True)
                else:
                    print('sig=%.1f k=%.2f chi=%.3f : no entry' % (sig, k, chi), flush=True)
    act = [r for r in rows if r['N']]
    check('B: every grid equilibrium has V >= joint floor at N f', all(r['r_VJ'] >= 1 - 1e-9 for r in act))
    check('B: every grid equilibrium has V >= joint floor at binding charge', all(r['r_VJb'] >= 1 - 1e-9 for r in act))
    check('B: joint floor exceeds V_I + V_IV on the grid', all(r['VJ'] > r['VI'] + r['VIV'] for r in act))
    check('B: rent covers bills (solvency) on the grid', all(r['r_rent'] >= 1 - 1e-12 for r in act))
    check('B: equilibrium rent never exceeds the cap Xi - chi R', all(r['xi_slack'] >= -1e-12 for r in act))
    check('B: law I inequality T G_e >= 2(Nf + C_R + kT)', all(r['Ge'] >= r['lawI'] - r['s'] - 1e-12 for r in act))
    cost_ratio = [r['Ge'] / (r['lawI'] - r['s']) for r in act]
    print('   T G_e / (2(Nf + C_R + kT)) on the grid: %.4f to %.4f' % (min(cost_ratio), max(cost_ratio)))
    check('B: on the grid the equilibrium report is worse than the floor report (s* > s_J) and the gap smaller (g* < g_J)',
          all(r['s'] > r['sJ'] and r['g'] < r['VJ'] - r['sJ'] for r in act))
    rr = np.array([r['r_VJ'] for r in act])
    rb = np.array([r['r_VJb'] for r in act])
    for key in ('r_sum', 'r_VI', 'r_VIV', 'r_II', 'r_lawI', 'r_rent'):
        v = np.array([r[key] for r in act])
        print('%s: min %.4f median %.4f max %.4f' % (key, v.min(), np.median(v), v.max()))
        RES.setdefault('B_summary', {})[key] = [v.min(), float(np.median(v)), v.max()]
    print('tightness V/VJ(Nf): min %.4f median %.4f max %.4f' % (rr.min(), np.median(rr), rr.max()))
    print('tightness V/VJ(N u_N): min %.4f median %.4f max %.4f' % (rb.min(), np.median(rb), rb.max()))
    RES['B'] = dict(rows=rows, summary=dict(r_VJ=[rr.min(), float(np.median(rr)), rr.max()],
                                           r_VJb=[rb.min(), float(np.median(rb)), rb.max()],
                                           n_active=len(act), n=len(rows)))
    for r in rows:
        if r['N']:
            TEX.append('B & %.1f & %.2f & %.3f & %d & %.4f & %.4f & %.4f & %.4f & %.4f & %.4f & %.3f & %.3f & %.3f & %.3f \\\\'
                       % (r['sig'], r['k'], r['chi'], r['N'], r['s'], r['g'], r['V'], r['sJ'], r['VJ'], r['VI'] + r['VIV'],
                          r['r_VJ'], r['r_VJb'], r['r_sum'], r['r_rent']))
        else:
            TEX.append('B & %.1f & %.2f & %.3f & 0 & \\multicolumn{10}{c}{no entry; error \\(V_0\\)} \\\\'
                       % (r['sig'], r['k'], r['chi']))
    # monopoly (N = 1 forced): rent against the largest rent any solvent profile can pay, sup Phi
    mono = []
    for D in (0.1, 0.01, 0.001):
        for chi, k in ((0.02, 0.1), (0.08, 0.02), (0.005, 0.3)):
            E = Econ(a=BM['a'], Sig=1.0, sig=1.0, D=D, nu=0.0, chi=chi, k=k)
            c = E.club(1)
            Vs = np.linspace(2 * k + 1e-3, E.V0 - 1e-3, 80)
            ph = [E.Phi(V) for V in Vs]
            j = int(np.argmax(ph))
            r = minimize_scalar(lambda V: -E.Phi(V), bounds=(Vs[max(j - 1, 0)], Vs[min(j + 1, 79)]), method='bounded',
                                options=dict(xatol=1e-12))
            mono.append(dict(D=D, chi=chi, k=k, V=c[2]['V'], u1=c[1], Fc=-r.fun, Vc=r.x))
            print('monopoly nu=0 Delta=%.3f chi=%.3f k=%.2f: V=%.6f, u_1=%.8f; sup Phi=%.8f at V=%.6f; u_1/sup=%.6f'
                  % (D, chi, k, c[2]['V'], c[1], -r.fun, r.x, c[1] / -r.fun), flush=True)
    check('B: monopoly rent never exceeds sup Phi', all(x['u1'] <= x['Fc'] + 1e-10 for x in mono))
    check('B: monopoly without a deadline attains sup Phi as Delta -> 0 (rent ratio within 2e-5 at Delta = 0.001)',
          all(abs(x['u1'] / x['Fc'] - 1) < 2e-5 for x in mono if x['D'] == 0.001),
          'ratios at Delta=0.1: %s' % ['%.5f' % (x['u1'] / x['Fc']) for x in mono if x['D'] == 0.1])
    RES['B_mono'] = mono
    # sigma-scaling: trading stage does not depend on sigma
    E1 = Econ(a=.25, Sig=1, sig=0.5, D=.1, nu=.5, chi=.02, k=.1)
    E2 = Econ(a=.25, Sig=1, sig=2.0, D=.1, nu=.5, chi=.02, k=.1)
    check('B: gap g_N(s) independent of sigma', abs(E1.eq(0.6, 3)['g'] - E2.eq(0.6, 3)['g']) < 1e-14)
    E3 = Econ(a=.25, Sig=1, sig=1.0, D=.1, nu=.5, chi=.04, k=.1)
    c2, c3 = E2.club(3), E3.club(3)
    E4 = Econ(a=.25, Sig=1, sig=2.0, D=.1, nu=.5, chi=.08, k=.1)
    c4 = E4.club(3)
    check('B: club outcome depends on (chi, sigma) only through chi/sigma', abs(c3[0] - c4[0]) < 1e-9,
          's*=%.10f vs %.10f' % (c3[0], c4[0]))


# --------------------------------------------------------------------------
# C. limits, comparative statics, structural checks on random draws
# --------------------------------------------------------------------------
def cont_gap(a, Sig, k, nu, s, N):
    kap = 2 * k
    As = Sig - 2 * a * s
    f = lambda g: math.sqrt(g / kap) - 1 - ((As - 2 * a * g) / g) / (2 * (N * (a + nu / 2) + (N - 1) * (As - 2 * a * g) / g))
    return brentq(f, kap, As / (2 * a) * (1 - 1e-15), xtol=1e-16)


def section_C():
    print('\n== C. limits and structure ==')
    # C1 continuous-time table of the chapter (Delta -> 0, nu = 0)
    E = Econ(a=.25, Sig=1, sig=1, D=1e-6, nu=0, chi=.02, k=.1)
    ref = {1: (0.5526, 0.7483, 1.3009, 2.38e-1), 2: (0.6490, 0.3713, 1.0203, 7.71e-2),
           3: (0.7491, 0.2899, 1.0390, 3.17e-2), 4: (0.8231, 0.2600, 1.0831, 1.65e-2),
           8: (1.0070, 0.2252, 1.2322, 3.24e-3)}
    ok = True
    for N, (s_, g_, V_, u_) in ref.items():
        c = E.club(N)
        ok &= abs(c[0] - s_) < 6e-5 and abs(c[2]['g'] - g_) < 6e-5 and abs(c[2]['V'] - V_) < 6e-5 and abs(c[1] / N / u_ - 1) < 5e-3
    check('C: Delta->0, nu=0 reproduces the continuous-time club table (N=1,2,3,4,8)', ok)
    # C2 limit gap equation with a deadline: first-order convergence in Delta
    errs = []
    for D in (0.04, 0.02, 0.01, 0.005):
        Ed = Econ(a=.25, Sig=1, sig=1, D=D, nu=0.5, chi=.02, k=.1)
        errs.append(Ed.eq(0.6, 3)['g'] - cont_gap(.25, 1, .1, .5, 0.6, 3))
    ratios = [errs[i] / errs[i + 1] for i in range(3)]
    check('C: discrete gap -> root of the limit equation with a -> a + nu/2 at rate O(Delta)',
          all(1.8 < r < 2.2 for r in ratios) and abs(errs[-1]) < 5e-3, 'errors %s' % ['%.2e' % x for x in errs])
    # C3 deadline lowers the gap, floor unchanged
    gs = []
    fls = []
    for nu in (0.0, 0.25, 0.5, 1.0, 2.0, 8.0):
        En = Econ(a=.25, Sig=1, sig=1, D=.1, nu=nu, chi=.02, k=.1)
        gs.append(En.eq(0.6, 2)['g'])
        fls.append(En.floor(0.02))
    check('C: equilibrium gap strictly decreasing in the announcement rate', all(np.diff(gs) < 0),
          ' '.join('%.4f' % x for x in gs))
    check('C: seasoned floor independent of the announcement rate', max(fls) - min(fls) < 1e-9, '%.6f' % fls[0])
    RES['C_nu'] = dict(nu=[0.0, 0.25, 0.5, 1.0, 2.0, 8.0], g=gs, floor=fls)
    ent_rows = []
    for nu in (0.0, 0.5, 2.0, 8.0):
        P = dict(BM); P['nu'] = nu
        En = Econ(**P)
        en = En.entry()
        fl = En.floor(en['N'] * P['f'])
        ent_rows.append(dict(nu=nu, N=en['N'], s=en['s'], g=en['eq']['g'], V=en['eq']['V'], u=en['u'], floor=fl,
                             ratio=en['eq']['V'] / fl))
        print('entry by nu=%.2f: N*=%d s*=%.4f g*=%.4f V*=%.4f u=%.5f floor=%.4f ratio=%.3f'
              % (nu, en['N'], en['s'], en['eq']['g'], en['eq']['V'], en['u'], fl, en['eq']['V'] / fl), flush=True)
        TEX.append('Cnu & %.1f & %d & %.4f & %.4f & %.4f & %.4f & %.3f \\\\' % (nu, en['N'], en['s'], en['eq']['g'], en['eq']['V'], fl, en['eq']['V'] / fl))
    RES['C_entry_nu'] = ent_rows
    # C4 random draws: unique root on the profitable interval, value coefficient = smaller Riccati root,
    #     capacity FOC, slope FOC, surface identity, V above floor
    rng = np.random.default_rng(7)
    nd, nroot_bad, worst = 0, 0, 0.0
    mono_bad = 0
    thr_bad = 0
    while nd < 400:
        a = math.exp(rng.uniform(math.log(0.02), math.log(2)))
        Sig = math.exp(rng.uniform(-1, 1))
        D = math.exp(rng.uniform(math.log(1e-3), math.log(2)))
        nu = rng.choice([0.0, math.exp(rng.uniform(-3, 2))])
        k = math.exp(rng.uniform(math.log(1e-3), math.log(0.5))) * Sig / (2 * a)
        N = int(rng.integers(1, 12))
        Er = Econ(a=a, Sig=Sig, sig=math.exp(rng.uniform(-1, 1)), D=D, nu=nu, chi=0.01, k=k)
        s = rng.uniform(0.02, 0.98) * Er.V0
        e = Er.eq(s, N)
        if Er.gmax(s) <= 2 * k:
            thr_bad += e is not None
            continue
        if e is None:
            thr_bad += 1
            continue
        nd += 1
        gm = Er.gmax(s)
        # profitable interval (g_1, gmax): g^2 = 2k gamma(g)
        g1 = brentq(lambda g: g - math.sqrt(2 * k * (Er.al2 * g + Er.iota(s))), 0, gm)
        gg = np.linspace(g1, gm * (1 - 1e-12), 4001)
        dv = np.array([Er.gap_resid(x, s, N) for x in gg])
        sc = int(np.sum(np.sign(dv[1:]) != np.sign(dv[:-1])))
        nroot_bad += sc != 1
        mono_bad += not np.all(np.diff(dv) > 0)
        z, A = Er.br_slope(e['tau'], e['lam'], e['th'])
        h = e['T'] * 1e-5
        capd = (Er.dev_payoff(e['T'] + h, e) - Er.dev_payoff(e['T'] - h, e)) / (2 * h)
        scale = e['m'] / e['Ttot']
        worst = max(worst, abs(z / e['bi'] - 1), abs(A / e['A'] - 1), abs(capd) / scale,
                    abs(Er.Psi(e['V'], s) - e['W']) / e['m'])
        if not (g1 < e['g'] < gm):
            nroot_bad += 1
    check('C: 400 random economies: exactly one root of the gap equation on the profitable interval', nroot_bad == 0)
    check('C: 400 random economies: gap residual strictly increasing on the profitable interval', mono_bad == 0,
          '%d exceptions' % mono_bad)
    check('C: 400 random economies: slope, Riccati, capacity and surface residuals < 1e-7 (relative)', worst < 1e-7,
          'worst %.2e' % worst)
    check('C: active equilibrium exists iff V_0 - s > 2k (no exception in the draws)', thr_bad == 0)
    # C5 threshold exactly
    Et = Econ(a=.25, Sig=1, sig=1, D=.1, nu=.5, chi=.02, k=.1)
    check('C: no active equilibrium at s = V_0 - 2k + 1e-9, one at s = V_0 - 2k - 1e-6',
          Et.eq(2 - .2 + 1e-9, 2) is None and Et.eq(2 - .2 - 1e-6, 2) is not None)
    # C6 heterogeneous linear deviations of one insider against the benchmark, random (z, T): none profitable
    e = Et.eq(0.65, 4)
    star = Et.lin_payoff(e['bi'], e['T'], e)
    bad = sum(Et.lin_payoff(e['bi'] * math.exp(rng.normal(0, 1)), e['T'] * math.exp(rng.normal(0, 1.5)), e) > star + 1e-13
              for _ in range(20000))
    check('C: 20000 random (slope, capacity) deviations, none profitable', bad == 0)
    # C7 a nonlinear deviation by simulation: x = z w + c w^3 with the equilibrium capacity,
    #    survival-weighted payoff from the stationary start, common random numbers
    M_, K_ = 200000, int(34 / (Et.nu * Et.D))
    xi = rng.normal(0, math.sqrt(Et.iota(0.65)), (K_, M_))
    uu = rng.normal(0, math.sqrt(Et.S), (K_, M_))
    pre0 = rng.normal(0, math.sqrt(e['gam']), M_)

    def sim(cc):
        lam, bi, th, tau = e['lam'], e['bi'], e['th'], e['tau']
        pre = pre0.copy()
        tot = 0.0
        for t in range(K_):
            x = bi * pre + cc * pre ** 3
            tot += (1 - Et.q) * Et.q ** t * np.mean(x * (th * pre - lam * x) - tau * x * x)
            pre = Et.al * (th * pre - lam * x - lam * uu[t]) + xi[t]
        return tot / Et.D
    base, dev1, dev2 = sim(0.0), sim(0.05 * e['bi'] / e['gam']), sim(-0.05 * e['bi'] / e['gam'])
    exact = e['A'] * e['gam'] * (1 - Et.c1 * e['phi'] ** 2) / Et.D
    check('C: simulated survival-weighted payoff of the equilibrium rule equals the Riccati value',
          abs(base / exact - 1) < 5e-3, '%.6f vs %.6f' % (base, exact))
    check('C: cubic deviations (common random numbers) lower the survival-weighted payoff',
          dev1 < base and dev2 < base, 'base %.6f dev %.6f %.6f' % (base, dev1, dev2))


# --------------------------------------------------------------------------
# D. Law III: the deadline lot in the same recursion
# --------------------------------------------------------------------------
def lot_envelope(V, Sig0, sig, nu):
    """Gbar(V) of the lot envelope: parametric closed form, flat below Sig0/3."""
    if V <= Sig0 / 3:
        return sig * math.sqrt(Sig0 / (2 * nu))

    def I(th):
        if abs(th) < 1e-6:
            return 0.5 - 2 * th / 3, 1 / 3 - th / 2, 0.5 - th / 3
        L = math.log1p(th)
        return ((L - th / (1 + th)) / th ** 2, (th + th / (1 + th) - 2 * L) / th ** 3, (th - L) / th ** 2)
    f = lambda th: Sig0 * (1 - I(th)[1] / I(th)[0]) - V
    th = brentq(f, 0.0, 1e9)
    I1, I2, J = I(th)
    return sig * math.sqrt(Sig0 / nu) * J / math.sqrt(I1)


def section_D():
    print('\n== D. embedding of the deadline lot ==')
    # D1 lot corner: Sigma = a = 0, s = 0, one insider, k -> 0, Delta -> 0
    out = []
    for D in (0.08, 0.04, 0.02, 0.01, 0.005):
        E = Econ(a=0, Sig=0.0, sig=1.0, D=D, nu=1.0, chi=0.0, k=1e-8)
        st = Transition(E, 1, 0.0, 1.0).solve()
        out.append((D, st['V'], st['m'] / E.nu, st['res'], abs(st['capres']) / E.k))
        print('lot N=1 Delta=%.3f: V=%.6f, m/nu=%.6f, max FOC residual %.2e, capacity residual %.2e' % out[-1], flush=True)
    # Neville extrapolation in Delta (error expansion in integer powers of Delta)
    def neville(xs, ys):
        ys = list(ys)
        n = len(xs)
        for j in range(1, n):
            for i in range(n - j):
                ys[i] = (xs[i + j] * ys[i] - xs[i] * ys[i + 1]) / (xs[i + j] - xs[i])
        return ys[0]
    Ds = [o[0] for o in out]
    V_ex2 = neville(Ds, [o[1] for o in out])
    G_ex2 = neville(Ds, [o[2] for o in out])
    check('D: lot corner, extrapolated error = Sigma_0/3 (tolerance 2e-4)', abs(V_ex2 - 1 / 3) < 2e-4, '%.6f' % V_ex2)
    check('D: lot corner, extrapolated profit per lot = sigma sqrt(Sigma_0/(2 nu)) (tolerance 2e-4)',
          abs(G_ex2 - math.sqrt(0.5)) < 2e-4, '%.6f vs %.6f' % (G_ex2, math.sqrt(0.5)))
    check('D: lot corner, path residuals < 1e-10', all(o[3] < 1e-10 and o[4] < 1e-8 for o in out))
    RES['D_lot'] = dict(rows=out, V_limit=V_ex2, G_limit=G_ex2)
    # D2 lot with capacity rent and N insiders against the lot envelope (E4)
    rows = []
    okb = True
    for k in (0.002, 0.01, 0.05):
        for N in (1, 2, 3):
            E = Econ(a=0, Sig=0.0, sig=1.0, D=0.04, nu=1.0, chi=0.0, k=k)
            st = Transition(E, N, 0.0, 1.0).solve()
            T = N * st['T']
            net = st['m'] - N * st['X'] / (2 * st['T']) - k * T
            bound = (math.exp(E.nu * E.D) - 1) / E.D * lot_envelope(st['V'], 1.0, 1.0, 1.0) * (1 - math.sqrt(2 * k / st['V'])) \
                if st['V'] > 2 * k else 0.0
            mcap = (math.exp(E.nu * E.D) - 1) / E.D * lot_envelope(st['V'], 1.0, 1.0, 1.0)
            okb &= net <= bound + 1e-12 and st['m'] <= mcap + 1e-12
            rows.append(dict(k=k, N=N, V=st['V'], net=net, bound=bound, m=st['m'], mcap=mcap, T=T,
                             val=N * (st['val'] - k * st['T']), res=st['res']))
            print('lot k=%.3f N=%d: V=%.5f net rent %.5f <= envelope %.5f (ratio %.3f); m/cap=%.3f'
                  % (k, N, st['V'], net, bound, net / bound, st['m'] / mcap), flush=True)
            TEX.append('D2 & %.3f & %d & %.4f & %.4f & %.4f & %.3f & %.3f \\\\' % (k, N, st['V'], net, bound, net / bound, st['m'] / mcap))
    check('D: lot equilibria with a capacity rent obey the lot envelope (E4)', okb)
    check('D: value recursion equals accounting payoff along the lot paths',
          all(abs(r['val'] - r['net']) < 1e-9 for r in rows))
    RES['D_lot_k'] = rows
    # D3 one economy with all four costs active: moving fundamental, prior at V_0, deadline, batches
    P = dict(BM)
    E = Econ(**P)
    V0 = E.V0
    f = P['f']

    def club_tr(N):
        def W(s):
            st = Transition(E, N, s, V0 - s).solve()
            return N * (st['val'] - E.k * st['T']) - E.chi * E.rho(s), st
        ss = np.linspace(0.15, V0 - 2 * E.k - 0.05, 12)
        ws = [W(s)[0] for s in ss]
        j = int(np.argmax(ws))
        lo, hi = ss[max(j - 1, 0)], ss[min(j + 1, len(ss) - 1)]
        r = minimize_scalar(lambda s: -W(s)[0], bounds=(lo, hi), method='bounded', options=dict(xatol=1e-9))
        s = r.x
        w, st = W(s)
        h = 1e-4
        dW = (W(s + h)[0] - W(s - h)[0]) / (2 * h)
        return s, w, st, dW
    tab = []
    N = 1
    while True:
        t = time.time()
        s, w, st, dW = club_tr(N)
        tab.append((N, s, w / N, st, dW))
        print('unseasoned N=%d: s=%.5f V=%.5f u_N=%.6f dW/ds=%.1e path residual %.1e (%.0fs)'
              % (N, s, st['V'], w / N, dW, st['res'], time.time() - t), flush=True)
        if w / N < f or N >= 12:
            break
        N += 1
    okN = [x for x in tab if x[2] >= f]
    N, s, u, st, dW = okN[-1]
    T = N * st['T']
    G = st['V'] - s
    H = st['H']
    R = E.rho(s)
    Ge = G - E.D * st['m'] ** 2 / E.sig ** 2
    r = math.sqrt(2 * E.k / Ge)
    Pi = st['m'] - N * st['X'] / (2 * st['T']) - E.k * T - N * f - E.chi * R
    Xi = E.Xi(G, H)
    sq = (st['m'] - r * Ge * T) ** 2 / (2 * T * Ge)
    cs = N * st['X'] / (2 * st['T']) - st['m'] ** 2 / (2 * T * Ge)
    capslack = Xi - st['m'] * (1 - r)
    ident = st['m'] * (1 - r) - N * f - E.chi * R - (Pi + sq + cs)
    check('D: unseasoned economy, budget identity of the batch theorem holds at the equilibrium', abs(ident) < 1e-11,
          '%.2e' % ident)
    check('D: unseasoned economy, all slack terms nonnegative', min(Pi, sq, cs, capslack) > -1e-11,
          'Pi=%.5f cap=%.5f square=%.2e CS=%.5f' % (Pi, capslack, sq, cs))
    check('D: averaged-innovation identity Delta H = Q + alpha^2 (1-q) P_0 - (1 - alpha^2 q) V',
          abs(E.D * H - (E.Q + E.al2 * (1 - E.q) * V0 - (1 - E.c1) * st['V'])) < 1e-12)
    cmax = E.sig * math.sqrt(H * G / (G + E.D * H))
    check('D: unseasoned economy, revenue below the cap c', st['m'] <= cmax, 'm=%.5f c=%.5f' % (st['m'], cmax))
    gam_, gg_, A_ = st['gam'], st['g'][1:], st['A']
    lam_ = (1 - gg_ / gam_) / st['beta']
    u_ = lam_ + st['tau'] - E.c1 * A_[2:len(gg_) + 2] * lam_ ** 2
    check('D: unseasoned path has A_t > 0, u_t > 0 and a monotone gap from g_0 to its long-run value',
          np.all(A_[1:len(gg_) + 1] > 0) and np.all(u_ > 0) and np.all(np.diff(st['g']) < 1e-13),
          'min A %.3g, min u %.3g' % (A_[1:len(gg_) + 1].min(), u_.min()))
    fl = E.floor(N * f, P0=V0)
    flb = E.floor(N * u, P0=V0)
    check('D: unseasoned equilibrium error above the batch-theorem floor', st['V'] > fl, 'V=%.5f floor=%.5f' % (st['V'], fl))
    ent = Econ(**P).entry()
    es = ent['eq']
    fls = E.floor(ent['N'] * f)
    RES['D_full'] = dict(N=N, s=s, V=st['V'], u=u, T=T, m=st['m'], H=H, G=G, Ge=Ge, Pi=Pi, Xi=Xi, capslack=capslack,
                         square=sq, CS=cs, floor=fl, floor_bind=flb, ratio=st['V'] / fl, ratio_bind=st['V'] / flb,
                         dW=dW, res=st['res'], g1=float(st['g'][1]), gK=float(st['g'][-1]),
                         table=[(x[0], x[1], x[3]['V'], x[2]) for x in tab],
                         seasoned=dict(N=ent['N'], s=ent['s'], V=es['V'], u=ent['u'], floor=fls, ratio=es['V'] / fls))
    print(json.dumps({k_: v for k_, v in RES['D_full'].items()}, indent=1))
    # D4 seasoned start is a fixed point of the same recursion
    e = E.eq(0.6, 2)
    st = Transition(E, 2, 0.6, e['g']).solve()
    check('D: with the prior at its long-run value the recursion returns the stationary equilibrium',
          abs(st['V'] - e['V']) < 1e-11 and abs(st['T'] - e['T']) < 1e-9 and abs(st['m'] - e['m']) < 1e-11)
    # D5 research degenerates in the lot corner
    E0 = Econ(a=0, Sig=0.0, sig=1.0, D=0.04, nu=1.0, chi=0.02, k=0.01)
    check('D: with Sigma = 0 the stationary research rate vanishes for every s > 0', abs(E0.rho(0.3)) < 1e-15)


if __name__ == '__main__':
    want = [x.upper() for x in sys.argv[1:]] or ['A', 'B', 'C', 'D']
    t0 = time.time()
    for sec in want:
        globals()['section_' + sec]()
    nf = sum(1 for _, ok in CHECKS if not ok)
    print('\n%d checks, %d failed, %.0f s' % (len(CHECKS), nf, time.time() - t0))
    tag = '' if len(want) == 4 else '_' + ''.join(want)
    with open(os.path.join(HERE, 'results%s.json' % tag), 'w') as fh:
        json.dump(dict(checks=CHECKS, results=RES), fh, indent=1, default=float)
    with open(os.path.join(HERE, 'tables_generated%s.tex' % tag), 'w') as fh:
        fh.write('\n'.join(TEX) + '\n')
    sys.exit(1 if nf else 0)
