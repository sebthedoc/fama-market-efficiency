"""Verification of indep_generic_rt.tex. Run: python3 verify_indep_generic_rt.py  (4 worker processes).

Part A: independent private signals at generic costs (exact best responses, hierarchy, solved examples).
Part B: the round-trip form on transition paths (exact chain test, gap certificate, lot corner).
"""
import math, sys, time
from multiprocessing import Pool
import numpy as np
from scipy.optimize import brentq, root, minimize, minimize_scalar
from scipy.linalg import eigvals
from indep_core import Model, market, profile_stats, path_cov, best_response, hankel, hierarchy, marginal_costs
from jbs_core import Econ, Transition
from rt_core import path_objects, chain, certificates, identity_residual

FAIL = []; NCHK = [0]
def check(name, ok):
    NCHK[0] += 1
    if not ok:
        FAIL.append(name); print("FAIL", name, flush=True)

# ---------------------------------------------------------------- Part A helpers
def closure(a, Sig, sig, nu, N, ts):
    """Closed form of the own-forecast equilibrium (three-state closure)."""
    n = N - 1
    u = lambda c: 2*a*c*(1+n*c)/(1-(N+1)*c); f = lambda c: 1+n*n*c*(1-c)/(1+n*c)**2
    c = brentq(lambda c: (2*a*u(c)+u(c)**2*f(c))/ts - Sig, 1e-15, (1-1e-13)/(N+1), xtol=1e-17, rtol=1e-15)
    Gm = u(c)/ts; Om = c*Gm/(1-c); b = math.sqrt(sig**2*ts*(1-c)/(c*(1+n*c)**2)); lam = N*b*Om/sig**2
    g = b*n*c*Gm/sig**2; h = g*b; d = a+ts*Gm+(2+n*c)*h; kap = a+ts*Gm+n*c*h
    D1 = nu+2*a+2*lam*b*(1+n*c); D2 = nu+a+d+lam*b*(1+n*c); Rs = lam*b/D1*(1-h/D2); xi = (1-2*Rs)/(2*(1-Rs))
    P11 = b*(1-xi)/D1; P21 = -lam*b*P11/D2
    rho = (-(nu+2*d)/h + math.sqrt(((nu+2*d)/h)**2 - 4*lam*P21*(nu+2*d-2*h)/(xi*h)))/2
    den = d*(kap+d)+h*h; p11 = 1/(2*kap+2*h*h*d/den); p12 = h*d*p11/den; p22 = h*p12/d
    chi = (xi/b)*b*b*Gm*Gm*(p11+2*rho*p12+rho*rho*p22)
    return dict(c=c, Gam=Gm, Om=Om, beta=b, lam=lam, h=h, kap=kap, xi=xi, k=2*xi*xi*Om, T=b/(2*xi), V=Gm+Om,
                U=b*Om*(1-xi), chi=chi)

def eq_point(m, tau, T, K=14):
    out = hierarchy(m, tau, T, K); r = out[-1]
    k, chi = marginal_costs(m, tau, T, r['F'], r['G'], r['c'], r['mk'], r['Cp'])
    return r, k, chi, out

def floor_split(m, tau, k, chi, V, net):
    """Floor of the joint budget at F = N net and the research part of the excess."""
    a, Sig, sig, N = m.a, m.Sig, m.sig, m.N
    F = N * net
    def best(Vv):
        if Vv <= 2*k: return -1e9, None
        f = lambda s: -(sig*math.sqrt(max(Sig-2*a*Vv, 0))*(1-math.sqrt(2*k/(Vv-s))) - chi*(Sig-2*a*s)/s**2)
        ss = np.linspace((Vv-2*k)*1e-4, (Vv-2*k)*(1-1e-9), 400); vals = [f(s) for s in ss]; j = int(np.argmin(vals))
        o = minimize_scalar(f, bounds=(ss[max(j-1, 0)], ss[min(j+1, 399)]), method='bounded', options=dict(xatol=1e-13))
        return -o.fun, o.x
    Vs = np.linspace(2*k*1.0001, V, 600); gv = [best(v)[0] - F for v in Vs]
    j = next(i for i, g in enumerate(gv) if g >= 0)
    Vf = Vs[0] if j == 0 else brentq(lambda v: best(v)[0] - F, Vs[j-1], Vs[j], xtol=1e-13)
    sJ = best(Vf)[1]
    sp = brentq(lambda s: Sig - 2*a*s - N*tau*s*s, 1e-12, Sig/(2*a))
    return Vf, sJ, sp, (sp - sJ)/(V - Vf)

def taskA_closure(arg):
    N, ts = arg; a, Sig, sig, nu = 0.25, 1.0, 1.0, 0.5
    m = Model(a, Sig, sig, nu, N); cl = closure(a, Sig, sig, nu, N, ts)
    F = np.array([[-(cl['kap']+cl['h'])]]); G = np.array([ts*cl['Gam']]); c = np.array([cl['beta']])
    mk = market(m, ts, F, G, c); ps = profile_stats(m, ts, cl['T'], F, G, c, mk); Cp, _ = path_cov(m, ts, F, G, c, mk)
    br = best_response(m, ts, cl['T'], F, G, c, mk=mk, Cpath=Cp)
    k, chi = marginal_costs(m, ts, cl['T'], F, G, c, mk, Cp)
    hs = hankel(br['F'], br['G'], br['c'])
    err = max(abs(ps['lam']/cl['lam']-1), abs(ps['V']/cl['V']-1), abs(ps['U']/cl['U']-1), abs(k/cl['k']-1))
    # off the closure capacity the same profile is not a best response
    br2 = best_response(m, ts, 2*cl['T'], F, G, c, mk=mk, Cpath=Cp); ps2 = profile_stats(m, ts, 2*cl['T'], F, G, c, mk)
    return dict(N=N, ts=ts, err=err, eps=br['U']-ps['U'], chi_err=abs(chi/cl['chi']-1), h2=hs[1]/hs[0],
                eps_off=br2['U']-ps2['U'], h2_off=(lambda x: x[1]/x[0])(hankel(br2['F'], br2['G'], br2['c'])))

def taskA_grid(arg):
    N, tau, T = arg; m = Model(0.25, 1.0, 1.0, 0.5, N)
    r, k, chi, out = eq_point(m, tau, T, 16)
    eps = [o['eps'] for o in out]
    Kconv = next((i+1 for i, e in enumerate(eps) if abs(e) < 1e-12), None)
    return dict(N=N, tau=tau, T=T, eps=eps, Kconv=Kconv, V=r['V'], lam=r['lam'], k=k, chi=chi, net=r['U']-k*T-chi*tau,
                res=max(o['res'] for o in out))

def taskA_solve(arg):
    N, k0, chi0, x0 = arg; m = Model(0.25, 1.0, 1.0, 0.5, N)
    if k0 is None:                      # x0 = (tau, T) given: the costs are those implied at this point
        _, k0, chi0, _ = eq_point(m, x0[0], x0[1]); x0 = [math.log(x0[0]), math.log(x0[1])]
    f = lambda x: (lambda e: [math.log(e[1]/k0), math.log(e[2]/chi0)])(eq_point(m, math.exp(x[0]), math.exp(x[1])))
    s = root(f, x0, tol=1e-12); tau, T = math.exp(s.x[0]), math.exp(s.x[1])
    r, k, chi, out = eq_point(m, tau, T)
    eps = [o['eps'] for o in out]
    br = best_response(m, tau, T, r['F'], r['G'], r['c'], mk=r['mk'], Cpath=r['Cp'])
    Gam = br['R'][0, 0]; Om = r['V'] - Gam
    W0 = r['U'] - k*T - chi*tau
    def W(tp):
        f = lambda lt: -(best_response(m, tau, T, r['F'], r['G'], r['c'], tau_own=tp, T_own=math.exp(lt), mk=r['mk'], Cpath=r['Cp'])['U'] - k*math.exp(lt))
        o = minimize_scalar(f, bounds=(math.log(T)-5, math.log(T)+5), method='bounded', options=dict(xatol=1e-10))
        return -o.fun - chi*tp
    facs = (0.02, 0.05, 0.1, 0.2, 0.4, 0.7, 0.9, 1.1, 1.4, 2.0, 4.0, 10.0, 30.0)
    devs = [W(tau*f_) - W0 for f_ in facs]
    capdev = max(best_response(m, tau, T, r['F'], r['G'], r['c'], T_own=T*f_, mk=r['mk'], Cpath=r['Cp'])['U'] - k*T*f_ - (r['U'] - k*T)
                 for f_ in (0.05, 0.2, 0.5, 0.8, 1.25, 2.0, 5.0, 20.0))
    mk = r['mk']; Ap = mk['A'] - (m.n/m.N)*np.outer(mk['Kp'], mk['ct'])
    om = np.r_[0, np.logspace(-5, 6, 4000)]
    reH = min(np.linalg.solve((m.nu/2 + 1j*w)*np.eye(len(Ap)) - Ap, mk['Kp'])[0].real for w in om)
    def eps1(x):
        F = np.array([[-math.exp(x[0])]]); G = np.array([1.0]); c = np.array([math.exp(x[1])])
        mk1 = market(m, tau, F, G, c); ps = profile_stats(m, tau, T, F, G, c, mk1)
        return best_response(m, tau, T, F, G, c, mk=mk1)['U'] - ps['U']
    best1 = min((minimize(eps1, x, method='Nelder-Mead', options=dict(xatol=1e-10, fatol=1e-17, maxiter=5000)).fun
                 for x in ([0.5, 0.0], [1.5, 1.0], [0.0, -1.0])))
    Vf, sJ, sp, share = floor_split(m, tau, k, chi, r['V'], W0) if W0 > 0 else (None, None, None, None)
    return dict(N=N, k0=k0, chi0=chi0, ok=s.success, tau=tau, T=T, k=k, chi=chi, V=r['V'], lam=r['lam'], U=r['U'], net=W0,
                eps=eps, hank=r['hankel'], Pmin=float(np.linalg.eigvalsh((br['P']+br['P'].T)/2).min()),
                Gam=Gam, Om=Om, corr=r['rev']/math.sqrt(r['Ex2']*Om), kchk=r['Ex2']/(2*T*T), devs=devs, capdev=capdev, reH=reH,
                best1=best1, Vf=Vf, sJ=sJ, sp=sp, share=share, K=r['K'], stab=br['stab'])

def taskA_scan(arg):
    N, tau = arg; m = Model(0.25, 1.0, 1.0, 0.5, N); best = (-9, None)
    for T in np.exp(np.linspace(math.log(0.1), math.log(60), 13)):
        try:
            r, k, chi, out = eq_point(m, tau, T, 16)
        except Exception:
            continue
        if abs(out[-1]['eps']) > 1e-10:
            print(f'  scan: N={N} tau={tau} T={T:.3f} not converged, left out', flush=True); continue
        net = r['U'] - k*T - chi*tau
        if net > best[0]: best = (net, T)
    return dict(N=N, tau=tau, best=best)

# ---------------------------------------------------------------- Part B helpers
def form_top(q, al, lam, th):
    """Largest eigenvalue of the truncated round-trip form in the weighted norm (dense, for cross-checks)."""
    K = len(lam); X = np.eye(K); w = np.zeros(K); M = np.zeros((K, K))
    for t in range(K):
        row = th[t]*w - lam[t]*X[t]
        M += q**t*0.5*(np.outer(X[t], row) + np.outer(row, X[t])); w = al*row
    D = q**(-np.arange(K)/2)
    return np.linalg.eigvalsh(D[:, None]*M*D[None, :])[-1]

def Lc(y, c, N):
    phi = 1 - y; eta = y/(N*phi)
    return N*(1 - c*phi)*(1 - eta)**2*(N - c*(N-1)*phi)**2/(phi*y)

def relation_residuals(E, N, o):
    """One-step relations (1), (2) of the text on a solved path."""
    y, phi, eps, g, gam = o['y'], o['phi'], o['eps'], o['gg'], o['gam']
    r = eps/phi; eta = y/(N*phi); th = o['th']
    vt = E.al2*g[:-1]/gam[1:]
    rho = E.q*vt*th[1:]*phi[:-1]/phi[1:]
    M = max(3, len(y)//3)
    r1 = np.max(np.abs((r[1:]/(1-r[1:]))/(rho*r[:-1]/(1-eta[:-1]-r[:-1])) - 1)[:M])
    r2 = np.max(np.abs((r[1:]**2/r[:-1]**2)/((y[1:]/y[:-1])*(vt/E.al2)*phi[:-1]**2/phi[1:]**3) - 1)[:M])
    cc = E.q*vt
    sgn = np.all(((rho <= 1) == (Lc(y[:-1], cc, N) >= E.al2*E.q*cc**2))[:M])
    return r1, r2, sgn, rho[:M].max()

def taskB_path(arg):
    kind, par = arg
    if kind == 'lot':
        D, k, N = par; E = Econ(0.0, 0.0, 1.0, D, 1.0, 0.0, k); s, g0 = 0.0, 1.0; tau = None
    elif kind == 'ou':
        k, N, s = par; E = Econ(0.25, 1.0, 1.0, 0.1, 0.5, 0.0, k); g0 = E.V0 - s; tau = None
    elif kind == 'ourent':
        frac, N, s = par; E0 = Econ(0.25, 1.0, 1.0, 0.1, 0.5, 0.0, 1.0); g0 = E0.V0 - s
        io = E0.iota(s); gam = E0.al2*g0 + io; gb = 0.0; w = 1 - E0.q
        for t in range(4000):
            gb += w*gam; w *= E0.q; gam = E0.al2*gam + io
        E = Econ(0.25, 1.0, 1.0, 0.1, 0.5, 0.0, frac*gb/2); tau = None
    tr = Transition(E, N, s, g0); st = tr.solve() if tau is None else tr.stats(tau)
    o = path_objects(E, N, st, tr.io); c = certificates(E, N, o)
    r1, r2, sgn, rhomax = relation_residuals(E, N, o)
    top = None
    if len(o['lam']) <= 800:
        top = form_top(E.q, E.al, o['lam'][:400], o['th'][:400])
    return dict(kind=kind, par=par, tau=st['tau'], V=st['V'], res=st['res'], rt=c['rt'], wor=c['wor'], gap=c['gap'],
                hmin=c['hmin'], ok=c['ok'], idres=identity_residual(E, N, o), r1=r1, r2=r2, sgn=sgn, top=top,
                ymax=o['y'].max(), k=E.k)

def taskB_random(arg):
    mode, seed, n = arg; rng = np.random.default_rng(seed)
    worst = dict(rt=-9.0, wor=-9.0, gap=-9.0, hmin=9.0); done = 0; bad = 0; rtfail = 0; relres = 0.0
    for i in range(n):
        if mode == 'rand':
            lot = rng.random() < 0.3
            D = float(np.exp(rng.uniform(np.log(0.02), np.log(2.0)))); nu = float(np.exp(rng.uniform(np.log(0.02), np.log(3.0))))
            N = int(rng.integers(1, 7)); sig = float(np.exp(rng.uniform(-1, 1)))
            if lot:
                E = Econ(0.0, 0.0, sig, D, nu, 0.0, 1.0); s = 0.0; g0 = float(np.exp(rng.uniform(-2, 2)))
            else:
                a = float(np.exp(rng.uniform(np.log(0.02), np.log(2.0)))); Sig = float(np.exp(rng.uniform(-1, 1)))
                E = Econ(a, Sig, sig, D, nu, 0.0, 1.0); s = E.V0*rng.uniform(0.02, 0.98); g0 = (E.V0-s)*float(np.exp(rng.uniform(-3, 3)))
            tau = float(np.exp(rng.uniform(np.log(1e-3), np.log(30.0))))/max(D, 0.05)
        else:
            D = float(np.exp(rng.uniform(np.log(0.05), np.log(3.0)))); nu = float(np.exp(rng.uniform(np.log(0.01), np.log(2.0))))
            N = int(rng.integers(1, 4)); a = float(np.exp(rng.uniform(np.log(0.005), np.log(1.0))))
            E = Econ(a, 1.0, 1.0, D, nu, 0.0, 1.0); s = E.V0*rng.uniform(0.3, 0.999); g0 = (E.V0-s)*float(np.exp(rng.uniform(0, 12)))
            tau = float(np.exp(rng.uniform(np.log(1e-5), np.log(3.0))))/D
        try:
            tr = Transition(E, N, s, g0, K=min(int(math.ceil(36.0/(nu*D))), 2500)); st = tr.stats(tau)
        except Exception:
            continue
        if not st['res'] < 1e-9: continue
        done += 1
        o = path_objects(E, N, st, tr.io); c = certificates(E, N, o)
        for kx in ('rt', 'wor', 'gap'): worst[kx] = max(worst[kx], float(c[kx]))
        worst['hmin'] = min(worst['hmin'], float(c['hmin']))
        rtfail += c['rt'] > 0
        bad += (c['gap'] > 0) or (not c['ok'])
    return dict(mode=mode, seed=seed, done=done, bad=int(bad), rtfail=int(rtfail), worst=worst)

def partB_algebra():
    rng = np.random.default_rng(7)
    # (i) chain test against the dense form on synthetic coefficient sequences
    agree = 0; npos = 0
    for i in range(400):
        K = 60; q = rng.uniform(0.5, 0.999); al = rng.uniform(0.7, 1.0)
        lam = np.exp(np.cumsum(rng.normal(0, rng.uniform(0.02, 0.6), K))); lam[40:] = lam[40]
        th = rng.uniform(0.5, 1.0, K); th[40:] = th[40]
        kap = q*al*al*th[1:]**2*lam[:-1]/(4*lam[1:])
        hmin, hend, ok = chain(kap); top = form_top(q, al, lam, th)
        # finite section: all leading minors positive iff h stays positive on the section
        h = 1.0; okfin = True
        for kk in kap:
            h = 1 - kk/h
            if h <= 0: okfin = False; break
        agree += (okfin == (top < 0)); npos += (top > 0)
    check('chain test equals sign of the dense form on 400 synthetic sequences', agree == 400)
    print(f" chain test vs dense eigenvalue: agreement {agree}/400, of which {npos} have a profitable round trip")
    lam = np.r_[1.0, np.full(199, 0.1)]; th = np.ones(200)
    kap = 0.99*0.99**2*th[1:]**2*lam[:-1]/(4*lam[1:])
    check('synthetic violating path fails the chain test', not chain(kap)[2])
    # (ii) one-step equivalence: rho_t <= 1 iff L_c(y_t) >= alpha^2 q c^2
    ok = 0; nfail = 0; ntest = 0
    for i in range(4000):
        N = int(rng.integers(1, 7)); q = rng.uniform(0.3, 0.9999); vt = rng.uniform(0.2, 1.0); al2 = rng.uniform(0.5, 1.0)
        y = rng.uniform(0.001, N/(N+1)*0.999); phi = 1-y; eta = y/(N*phi); r = rng.uniform(0.001, 0.999)*(1-eta)
        sig = lambda yp: math.sqrt(yp/y*vt/al2)*phi/(1-yp)**1.5
        rho = lambda yp: q*vt*(1-yp*(N-1)/N)*phi/(1-yp)
        fn = lambda yp: (1-eta-r)*sig(yp)/rho(yp) + r*sig(yp) - 1
        yp = brentq(fn, 1e-14, 1-1e-12, xtol=1e-15)
        c = q*vt; lhs = Lc(y, c, N); rhs = al2*q*c*c
        if abs(lhs/rhs-1) < 1e-9: continue
        ntest += 1; ok += ((rho(yp) <= 1) == (lhs >= rhs)); nfail += rho(yp) > 1
    check('one-step equivalence of the gap certificate with L_c(y) >= alpha^2 q c^2', ok == ntest and ntest >= 3990 and nfail > 0)
    print(f" one-step equivalence: {ok} of {ntest} random states agree ({nfail} violate the certificate)")
    # (iii) the failure set of L_c is upward closed, and the simple bounds
    up = True; b2 = True; b1 = True
    for N in list(range(1, 13)) + [20, 50, 200]:
        ys = np.linspace(1e-4, N/(N+1)*(1-1e-6), 4000)
        for c in np.r_[np.linspace(0.02, 1.0, 50), 0.999, 0.9999]:
            L = Lc(ys, c, N); f = L < c*c
            if f.any():
                j = np.argmax(f); up &= bool(f[j:].all()) and bool(np.all(np.diff(L[j:]) < 0))
            if N >= 2:
                yb = (N - math.sqrt(N))/(N + 1 - math.sqrt(N)); b2 &= bool(np.all(L[ys <= yb] >= c*c*(1-1e-12)))
        if N == 1:
            for q in np.linspace(0.01, 0.9999, 300):
                yb = min(0.2, math.sqrt(1-q)/2); b1 &= bool(np.all(Lc(ys[ys <= yb], q, 1) >= q**3))
    check('failure set of L_c is upward closed and L_c decreases on it', up)
    check('bound for N >= 2: y <= (N - sqrt N)/(N + 1 - sqrt N)', b2)
    check('bound for N = 1: y <= min(1/5, sqrt(1-q)/2)', b1)
    # (iv) continuous-time identity
    mx = 0.0
    for i in range(2000):
        psi = rng.uniform(0, 1); nu = rng.uniform(0, 3); ig = rng.uniform(0, 3); N = int(rng.integers(1, 9)); Th = rng.uniform(0, 5)
        dpsi = (1-psi)*(psi*(nu+ig) + psi*N*(N-2)*Th*(1-psi)**2 - N*Th*(1-psi)**3)
        lhs = dpsi + N*Th*(1-psi)**3; rhs = psi*(1-psi)*(nu + ig + N*(N-1)*Th*(1-psi)**2)
        mx = max(mx, abs(lhs-rhs))
    check('continuous-time identity', mx < 1e-12)
    print(f" algebra: upward closed {up}, bounds {b2} {b1}, continuous-time identity residual {mx:.1e}")

if __name__ == '__main__':
    t0 = time.time(); pool = Pool(4)
    jA1 = pool.map_async(taskA_closure, [(N, ts) for N in (2, 3, 5) for ts in (0.3, 1.3, 6.0)])
    jA2 = pool.map_async(taskA_grid, [(N, tau, T) for N in (2, 3, 5) for tau in (0.3, 1.3, 6.0) for T in (0.5, 2.0, 8.0)])
    jA3 = pool.map_async(taskA_solve, [(2, 0.02, 0.05, [1.0, 1.7]), (2, 0.05, 0.03, [1.2, 1.0]), (2, 0.005, 0.1, [0.7, 2.5]),
                                       (3, 0.01, 0.02, [1.8, 2.1]),
                                       (4, None, None, [300.0, 0.843]), (5, None, None, [300.0, 0.495]), (4, None, None, [3.0, 60.0])])
    jA4 = pool.map_async(taskA_scan, [(N, tau) for N in (3, 4, 5) for tau in (1.0, 3.0, 10.0, 30.0, 100.0, 300.0)])
    lots = [('lot', (D, 1e-8, 1)) for D in (0.08, 0.04, 0.02, 0.01, 0.005, 0.0025)]
    tabs = [('lot', (0.04, k, N)) for k in (0.002, 0.01, 0.05) for N in (1, 2, 3)]
    ous = [('ou', p) for p in ((0.1, 6, 0.75545), (0.1, 1, 0.53), (0.1, 3, 0.7), (0.02, 4, 0.8), (0.3, 2, 0.6), (0.01, 2, 0.5))]
    rents = [('ourent', (f, 3, 0.75)) for f in (0.05, 0.2, 0.5, 0.8, 0.95)]
    jB1 = pool.map_async(taskB_path, lots + tabs + ous + rents, chunksize=1)
    jB2 = pool.map_async(taskB_random, [('rand', s, 120) for s in (1, 2, 3, 4)] + [('adv', s, 120) for s in (11, 12, 13, 14)], chunksize=1)

    print("== Part A: independent private signals ==")
    print(" A1 closure points: exact best response to the three-state profile")
    for r in jA1.get():
        print(f"  N={r['N']} tau={r['ts']}: rel err (lam,V,U,k)={r['err']:.1e} chi err={r['chi_err']:.1e} eps={r['eps']:+.1e} "
              f"sigma2/sigma1 of BR={r['h2']:.1e} | at 2T*: eps={r['eps_off']:.3e} sigma2/sigma1={r['h2_off']:.2e}")
        check('closure objects', r['err'] < 1e-9); check('closure chi', r['chi_err'] < 1e-6)
        check('closure eps = 0', abs(r['eps']) < 1e-12); check('closure cancellation', r['h2'] < 1e-6)
        check('off closure: gain positive and no cancellation', r['eps_off'] > 1e-8 and r['h2_off'] > 1e-4)
    print(" A2 best-response hierarchy on a grid (gain eps_K of the best response to the K-th profile)")
    worstK = 0; lowfac = 1e9
    for r in jA2.get():
        e = r['eps']; worstK = max(worstK, r['Kconv'] or 99)
        print(f"  N={r['N']} tau={r['tau']} T={r['T']}: eps_1..8=" + " ".join(f"{x:.0e}" for x in e[:8]) + f" | K(eps<1e-12)={r['Kconv']} "
              f"V={r['V']:.6f} k={r['k']:.5f} chi={r['chi']:.5f} net={r['net']:+.5f} res={r['res']:.0e}")
        check('hierarchy converges', r['Kconv'] is not None and abs(e[-1]) < 1e-13); check('hierarchy residuals', r['res'] < 1e-9)
        check('gains nonnegative', min(e) > -1e-13)
        lowfac = min(lowfac, min(x/y for x, y in zip(e[:-1], e[1:]) if y > 1e-13))
    print(f"  largest K needed for eps < 1e-12 on the grid: {worstK}; least factor per step while the gain exceeds 1e-13: {lowfac:.1f}")
    print(" A3 solved equilibria at prescribed generic costs")
    for r in jA3.get():
        print(f"  N={r['N']} (k,chi)=({r['k0']:.6g},{r['chi0']:.6g}): tau={r['tau']:.10f} T={r['T']:.10f} V={r['V']:.10f} lam={r['lam']:.10f} "
              f"U={r['U']:.10f} net={r['net']:+.8f}")
        print("    eps_K: " + " ".join(f"{x:.1e}" for x in r['eps'][:9]))
        print("    Hankel values: " + " ".join(f"{x:.2e}" for x in r['hank']) + f"  min eig P={r['Pmin']:.1e} closed-loop abscissa={r['stab']:.3f}")
        print(f"    Gamma={r['Gam']:.8f} Omega={r['Om']:.8f} corr(x,e)={r['corr']:.8f} E x^2/(2T^2)={r['kchk']:.12f} "
              f"cost residuals={abs(r['k']/r['k0']-1):.1e},{abs(r['chi']/r['chi0']-1):.1e}")
        print(f"    deviations: capacity max gain={r['capdev']:+.2e}, precision (13 values, capacity re-optimised) max gain={max(r['devs']):+.2e}, "
              f"min Re H={r['reH']:.2e}, best one-dimensional profile gain={r['best1']:.3e}")
        if r['Vf']:
            print(f"    floor={r['Vf']:.6f} V/floor={r['V']/r['Vf']:.4f} s_pool={r['sp']:.5f} s_J={r['sJ']:.5f} research part={r['share']:+.4f}")
        check('cost solve', r['ok'] and abs(r['k']/r['k0']-1) < 1e-9 and abs(r['chi']/r['chi0']-1) < 1e-9)
        check('eps at machine precision', abs(r['eps'][-1]) < 1e-13); check('capacity FOC identity', abs(r['kchk']/r['k']-1) < 1e-8)
        check('no profitable capacity deviation', r['capdev'] < 1e-10); check('no profitable precision deviation on the grid', max(r['devs']) < 1e-10)
        check('impact transfer function positive real', r['reH'] > -1e-12); check('no one-dimensional equilibrium', r['best1'] > 1e-9)
        check('orders not proportional to the own estimate', r['corr'] < 1 - 1e-7); check('value matrix positive semidefinite and closed loop stable', r['Pmin'] > -1e-9 and r['stab'] < 0)
        check('net payoff positive', r['net'] > 0)
    print(" A4 largest net payoff over capacity (13 values) at each precision")
    for r in jA4.get():
        print(f"  N={r['N']} tau={r['tau']}: max net={r['best'][0]:+.6f} at T={r['best'][1]:.3f}")
    print("== Part B: round-trip form ==")
    partB_algebra()
    print(" B1 solved paths")
    for r in jB1.get():
        tag = {'lot': 'lot (D,k,N)=', 'ou': 'OU (k,N,s)=', 'ourent': 'OU rent share (f,N,s)='}[r['kind']] + str(r['par'])
        top = '' if r['top'] is None else f" form_top={r['top']:+.2e}"
        print(f"  {tag}: tau={r['tau']:.5g} V={r['V']:.5f} res={r['res']:.0e} RT={r['rt']:+.5f} quarter={r['wor']:+.5f} gap={r['gap']:+.5f} "
              f"h_min={r['hmin']:.4f} id={r['idres']:.0e} rel=({r['r1']:.0e},{r['r2']:.0e}){top}")
        check('path residual', r['res'] < 1e-10); check('identity for kappa', r['idres'] < 1e-8)
        check('one-step relations', r['r1'] < 1e-7 and r['r2'] < 1e-7 and r['sgn'])
        check('exact chain test', r['ok'] and r['hmin'] > 0); check('gap certificate', r['gap'] < 0)
        if r['top'] is not None: check('dense form negative', r['top'] < 0)
    print(" B2 random economies with prescribed capacity")
    tot = 0
    for r in jB2.get():
        w = r['worst']; tot += r['done']
        print(f"  {r['mode']} seed {r['seed']}: {r['done']} paths, (RT) fails on {r['rtfail']}, worst RT={w['rt']:+.4f} quarter={w['wor']:+.2e} "
              f"gap={w['gap']:+.2e} h_min={w['hmin']:.4f}, violations of gap certificate or chain test: {r['bad']}")
        check('random: no violation', r['bad'] == 0 and w['gap'] < 0 and w['hmin'] > 0)
    print(f"  total random paths: {tot}")
    print(f"{NCHK[0]} checks, {len(FAIL)} failures, {time.time()-t0:.0f} s")
    sys.exit(1 if FAIL else 0)
