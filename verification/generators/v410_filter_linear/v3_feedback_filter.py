"""Monte Carlo check of the representation theorem and of the entropy balance for
   dmu = -a mu dt + sqrt(S) dW,  mu_0 = xi + zeta,  xi ~ Gamma_0 (two atoms), zeta ~ N(0,v0),
   dY  = c_t (mu_t - p_t) dt + dB,   c_t = loading functional of the past of Y (history dependent).
Case 'bounded'  : c_t = 1 + 0.8 tanh(2 Y_t),                     p_t = Bayesian price m_t (closed loop)
Case 'unbounded': c_t = 1 + |Y_t| + 0.5 max_{s<=t}|Y_s|,          p_t = 0.5 Y_t (frozen linear rule)
Part A: calibration of the claimed conditional law (many paths).
Part B: pathwise entropy balance residual under time-step refinement (few paths, x-quadrature).
"""
import numpy as np, sys
a, S, v0, T = 0.5, 0.4, 0.3, 1.0
xis = np.array([-1.0, 1.2]); pri = np.array([0.4, 0.6])

def loading(case, Y, Ymax):
    return 1 + 0.8*np.tanh(2*Y) if case == 'bounded' else 1 + np.abs(Y) + 0.5*Ymax

def run(case, npaths, nsteps, rng, dWfine=None, dBfine=None, mu0=None, xi_idx=None, record=False):
    dt = T/nsteps
    if xi_idx is None:
        xi_idx = rng.choice(2, size=npaths, p=pri); mu0 = xis[xi_idx] + np.sqrt(v0)*rng.normal(size=npaths)
    mu = mu0.copy(); Y = np.zeros(npaths); Ymax = np.zeros(npaths)
    g = np.full(npaths, v0); Psi = np.ones(npaths); m0 = np.zeros(npaths); A = np.zeros(npaths); Bq = np.zeros(npaths)
    intc2 = np.zeros(npaths); rec = []
    for k in range(nsteps):
        if dWfine is None:
            dW = rng.normal(0, np.sqrt(dt), npaths); dB = rng.normal(0, np.sqrt(dt), npaths)
        else:
            r = dWfine.shape[1]//nsteps
            dW = dWfine[:, k*r:(k+1)*r].sum(1); dB = dBfine[:, k*r:(k+1)*r].sum(1)
        c = loading(case, Y, Ymax)
        E = np.exp(np.outer(A, xis) - 0.5*np.outer(Bq, xis**2))*pri; w = E/E.sum(1, keepdims=True)
        xh = w @ xis; m = m0 + Psi*xh
        p = m if case == 'bounded' else 0.5*Y
        e = -c*p
        if record: rec.append((g.copy(), Psi.copy(), m0.copy(), w.copy(), c.copy(), e.copy()))
        dY = (c*mu + e)*dt + dB
        dB0 = dY - (c*m0 + e)*dt
        A += Psi*c*dB0; Bq += Psi**2*c**2*dt
        m0 += -a*m0*dt + g*c*dB0
        Psi *= np.exp(-(a + c**2*g)*dt)
        g = (g + (S - 2*a*g)*dt)/(1 + c**2*g*dt)
        mu += -a*mu*dt + np.sqrt(S)*dW
        Y += dY; Ymax = np.maximum(Ymax, np.abs(Y)); intc2 += c**2*dt
        if record: rec[-1] = rec[-1] + (dY.copy(),)
    E = np.exp(np.outer(A, xis) - 0.5*np.outer(Bq, xis**2))*pri; w = E/E.sum(1, keepdims=True)
    out = dict(mu=mu, Y=Y, g=g, Psi=Psi, m0=m0, w=w, xi_idx=xi_idx, intc2=intc2)
    if record:
        rec.append((g.copy(), Psi.copy(), m0.copy(), w.copy(), None, None, None)); out['rec'] = rec
    return out

def partA(case, rng, npaths=400000, nsteps=2000):
    o = run(case, npaths, nsteps, rng)
    mu, Y, g, Psi, m0, w = o['mu'], o['Y'], o['g'], o['Psi'], o['m0'], o['w']
    mc = m0[:, None] + Psi[:, None]*xis[None, :]              # component means
    m = (w*mc).sum(1); V = g + (w*mc**2).sum(1) - m**2
    is1 = (o['xi_idx'] == 1).astype(float)
    tests = {'1': np.ones(npaths), 'tanh(Y_T)': np.tanh(Y), 'tanh(m_T)': np.tanh(m), 'gamma_T': g/g.mean(), 'w1': w[:, 1]}
    print(f"-- case {case}: {npaths} paths, dt={T/nsteps:g};  int c^2 dt: mean {o['intc2'].mean():.2f}, max {o['intc2'].max():.1f};"
          f"  gamma_T in [{g.min():.4f},{g.max():.4f}]")
    worst = 0.0
    for name, G in tests.items():
        rows = [('E[(mu-m)G]', (mu-m)*G), ('E[((mu-m)^2-V)G]', ((mu-m)**2-V)*G), ('E[(1{xi=xi2}-w2)G]', (is1-w[:, 1])*G),
                ('E[(cos(mu)-pi cos)G]', (np.cos(mu) - (w*np.exp(-g[:, None]/2)*np.cos(mc)).sum(1))*G)]
        for lab, q in rows:
            z = q.mean()/(q.std()/np.sqrt(npaths)); worst = max(worst, abs(z))
            print(f"   G={name:10s} {lab:22s} = {q.mean(): .5f}  (z = {z: .2f})")
    # conditional Gaussianity given (F_T, xi): standardised residual
    zr = (mu - mc[np.arange(npaths), o['xi_idx']])/np.sqrt(g)
    print(f"   residual (mu - m^xi)/sqrt(gamma): mean {zr.mean(): .4f} var {zr.var():.4f} kurt {np.mean(zr**4):.3f} "
          f"corr with Y_T {np.corrcoef(zr, Y)[0,1]: .4f}, corr(z^2, gamma_T) {np.corrcoef(zr**2, g)[0,1]: .4f}")
    return worst

def balance(case, rng, npaths=6, nfine=2**16, levels=(2**10, 2**12, 2**14, 2**16)):
    dWf = rng.normal(0, np.sqrt(T/nfine), (npaths, nfine)); dBf = rng.normal(0, np.sqrt(T/nfine), (npaths, nfine))
    xi_idx = rng.choice(2, size=npaths, p=pri); mu0 = xis[xi_idx] + np.sqrt(v0)*rng.normal(size=npaths)
    x = np.linspace(-9, 9, 3601); dx = x[1]-x[0]
    print(f"-- case {case}: pathwise entropy balance, {npaths} paths, residual sup_t |H_t-H_0+int I - int P - M_t|")
    res_all = []
    for ns in levels:
        o = run(case, npaths, ns, rng, dWf, dBf, mu0, xi_idx, record=True); rec = o['rec']; dt = T/ns
        def stats(g, Psi, m0, w):
            mc = m0[:, None] + Psi[:, None]*xis[None, :]
            ph = np.exp(-(x[None, None, :]-mc[:, :, None])**2/(2*g[:, None, None]))/np.sqrt(2*np.pi*g[:, None, None])
            f = (w[:, :, None]*ph).sum(1); fp = (w[:, :, None]*ph*(-(x[None, None, :]-mc[:, :, None])/g[:, None, None])).sum(1)
            m = (w*mc).sum(1); V = g + (w*mc**2).sum(1) - m**2
            lf = np.log(np.maximum(f, 1e-300))
            H = -(f*lf).sum(1)*dx; J = (fp**2/np.maximum(f, 1e-300)).sum(1)*dx
            gg = -(f*lf*(x[None, :]-m[:, None])).sum(1)*dx
            return H, J, gg, m, V
        H0 = None; acc = np.zeros(npaths); Mt = np.zeros(npaths); sup = np.zeros(npaths); totM = np.zeros(npaths)
        stride = max(1, ns//1024)
        # midpoint-free Euler sums on the scheme's own grid
        for k in range(ns):
            g, Psi, m0, w, c, e, dY = rec[k]
            H, J, gg, m, V = stats(g, Psi, m0, w)
            if H0 is None: H0 = H
            sup = np.maximum(sup, np.abs(H - H0 + acc - Mt))
            dBbar = dY - (c*m + e)*dt
            acc += (0.5*c**2*V - (-a + 0.5*S*J))*dt
            Mt += c*gg*dBbar; totM += (c*gg)**2*dt
        g, Psi, m0, w = rec[-1][:4]; H = stats(g, Psi, m0, w)[0]
        sup = np.maximum(sup, np.abs(H - H0 + acc - Mt))
        res_all.append(sup.max())
        print(f"   dt = T/{ns:<6d}  max over paths {sup.max():.3e}   (|H_T-H_0| up to {np.abs(H-H0).max():.2f}, <M>_T up to {totM.max():.3f})")
    return res_all

if __name__ == '__main__':
    rng = np.random.default_rng(7)
    ok = True
    for case in ('bounded', 'unbounded'):
        wz = partA(case, rng); print(f"   worst |z| = {wz:.2f}"); ok &= wz < 4.0
    for case in ('bounded', 'unbounded'):
        r = balance(case, rng); ok &= (r[-1] < r[0]/4) and r[-1] < 2e-2
    print("PASS" if ok else "FAIL")
    raise SystemExit(0 if ok else 1)
