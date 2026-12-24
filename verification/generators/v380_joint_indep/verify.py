"""Verification of joint_indep_signals.tex.  Single process.  Run: python3 verify.py"""
import math, itertools
import numpy as np
from scipy.linalg import solve_continuous_are as care, solve_continuous_lyapunov as lyap
from scipy.optimize import brentq, minimize_scalar
from jbs_core import Econ, Transition

FAIL = []; N_CHECK = [0]
def check(name, ok):
    N_CHECK[0] += 1
    if not ok:
        FAIL.append(name); print("FAIL", name)

# ==== Part 1
class Indep:
    """Closed-form own-forecast equilibrium with N>=2 independent signals."""
    def __init__(s, a, Sig, sig, nu, N, ts):
        s.a, s.Sig, s.sig, s.nu, s.N, s.ts = a, Sig, sig, nu, N, ts
        n = s.n = N - 1
        u = lambda c: 2*a*c*(1+n*c)/(1-(N+1)*c)
        f = lambda c: 1+n*n*c*(1-c)/(1+n*c)**2
        c = s.c = brentq(lambda c: (2*a*u(c)+u(c)**2*f(c))/ts - Sig, 1e-15, (1-1e-13)/(N+1), xtol=1e-17, rtol=1e-15)
        G = s.G = u(c)/ts
        Om = s.Om = c*G/(1-c)
        b = s.b = math.sqrt(sig**2*ts*(1-c)/(c*(1+n*c)**2))
        s.lam = N*b*Om/sig**2
        s.g = b*n*c*G/sig**2                      # rivals' gain on order flow
        s.ky = ts*G
        s.kap = a + ts*G*f(c)
        lam, g = s.lam, s.g
        kz = a + s.ky + b*(n*lam*(1-c) - g*(n-1-n*c))
        a1 = a + lam*b*(1+n*c) - lam*b             # a + lam*b*n*c
        D1 = nu + 2*a + 2*lam*b*(1+n*c)
        D2 = nu + a + kz + lam*b*(1+n*c)
        F = 1 - g*b/D2
        R = lam*b*F/D1
        s.R = R
        s.xi = (1-2*R)/(2*(1-R))                   # tau_c*beta
        s.tc = s.xi/b
        s.k = 2*s.xi**2*Om
        s.P11 = b*(1-s.xi)/D1
        s.P21 = -lam*b*s.P11/D2
        s.kz, s.a1 = kz, a1
        s.P22 = None
        s.V = G + Om
        s.u_gross = b*Om*(1-2*s.xi)                # revenue minus capacity (rent and execution)
        # marginal value of own precision: tau_c * G^2 * int (k' e^{A t} w)^2 dt
        qa = (g*g/s.tc); qb = 2*lam*s.P21*g/s.tc - nu - 2*kz; qc = lam*lam*s.P21**2/s.tc - 2*lam*b*s.P21
        s.P22 = 2*qc/(-qb + math.sqrt(qb*qb - 4*qa*qc))
        gz = -(lam*s.P21 + g*s.P22)/s.tc           # feedback on z
        kfb = np.array([b - gz*n*c, gz])
        Ae = np.array([[-a - s.ky, -g*b], [0.0, 0.0]])
        Ae[1, 0] = n*s.ky*(1-c)                     # n k_y (1-c) row, column u
        Ae[1, 1] = -a - s.ky + g*b*(n-1-n*c) - n*lam*b - n*c*(g-lam)*b
        Ae[0, 1] = -lam*b - (g-lam)*b
        Ae[0, 0] = -a - s.ky
        Ae[1, 0] = n*s.ky - n*c*s.ky
        w = np.array([1.0, n*c])
        X = lyap(Ae, -G*G*np.outer(w, w))
        s.kfb = kfb
        # closed form
        h = g*b; kap = a + s.ky + n*c*h; d = a + s.ky + h*(2+n*c)
        den = d*(kap+d) + h*h
        pp = 1/(2*kap + 2*h*h*d/den); qq = h*d*pp/den; rr = h*qq/d
        lP = lam*s.P21
        rho = (-(nu+2*d)/h + math.sqrt(((nu+2*d)/h)**2 - 4*lP*(nu+2*d-2*h)/(s.xi*h)))/2
        s.chi = s.tc*b*b*G*G*(pp + 2*rho*qq + rho*rho*rr)
        s.res_closed = max(abs(s.chi/(s.tc*kfb @ X @ kfb) - 1), abs(rho - gz/b),
                           abs(d - kz)/d, abs(kap - s.kap)/kap)
        s.u_net = s.u_gross - s.chi*ts
    # deviator filter with precision tp
    def filt(s, tp):
        a, n, b, g, lam, ky, sig = s.a, s.n, s.b, s.g, s.lam, s.ky, s.sig
        F = np.array([[-a, -lam*b], [ky*n, -a-ky+g*b*(n-1-n*s.c) - n*lam*b]])
        Gm = np.zeros((2, 3))                      # W, sum of rival signal noise, B
        Gm[0, 0] = math.sqrt(s.Sig); Gm[0, 2] = -lam*sig
        Gm[1, 1] = ky*math.sqrt(n/s.ts); Gm[1, 2] = n*(g-lam)*sig
        Q = Gm @ Gm.T
        H = np.array([[1.0, 0], [0, b]])
        Ro = np.diag([1/tp, sig**2])
        Nc = np.zeros((2, 2)); Nc[:, 1] = Gm[:, 2]*sig
        Rm = care(F.T, H.T, Q, Ro, s=Nc)
        K = (Rm @ H.T + Nc) @ np.linalg.inv(Ro)
        return F, Q, H, Ro, Rm, K
    def prior_cov(s):
        if not hasattr(s, '_C0'):
            F, Q, H, Ro, Rm, K = s.filt(s.ts)
            v = np.array([1.0, s.n*s.c])
            # filtered state under x = beta v: Xhat' = F Xhat + bx x + K dI
            bx = np.array([-s.lam, s.n*(s.g - s.lam)])
            Acl = F + np.outer(bx, [s.b, 0.0])
            Cx = lyap(Acl, -K @ Ro @ K.T)
            s._C0 = Cx + Rm
        return s._C0
    def value(s, tp, tc):
        """best survival-weighted x v - tc x^2 of a deviator with signal precision tp."""
        F, Q, H, Ro, Rm, K = s.filt(tp)
        bx = np.array([-s.lam, s.n*(s.g - s.lam)])
        A = F - s.nu/2*np.eye(2)
        X = care(A, bx.reshape(2, 1), np.zeros((2, 2)), np.array([[tc]]), s=np.array([[-0.5], [0.0]]))
        P = -X
        kfb = (np.array([1.0, 0]) + 2*P @ bx)/(2*tc)
        val = s.nu*np.trace(P @ (s.prior_cov() - Rm)) + np.trace(P @ (K @ Ro @ K.T))
        return val, kfb, P
    def payoff(s, tp):
        """value net of capacity, maximised over capacity."""
        f = lambda lt: -(s.value(tp, math.exp(lt))[0] - s.k/(2*math.exp(lt)))
        l0 = math.log(s.tc)
        r = minimize_scalar(f, bounds=(l0-2.5, l0+2.5), method='bounded', options=dict(xatol=1e-9))
        return -r.fun
    def full_cov(s):
        """stationary covariance of (mu, p, e_1..e_N) with everybody on the equilibrium path."""
        N, a, b, g, lam, ky, sig = s.N, s.a, s.b, s.g, s.lam, s.ky, s.sig
        d = N + 1                                  # u=mu-p, e_1..e_N
        F = np.zeros((d, d)); Gm = np.zeros((d, N+2))
        F[0, 0] = -a; F[0, 1:] = -lam*b
        Gm[0, 0] = math.sqrt(s.Sig); Gm[0, -1] = -lam*sig
        for j in range(1, d):
            F[j, 0] = ky; F[j, j] = -a-ky - g*b*s.n*s.c
            for l in range(1, d):
                if l != j: F[j, l] += g*b
                F[j, l] += -lam*b
            Gm[j, j] = ky/math.sqrt(s.ts); Gm[j, -1] = (g-lam)*sig
        return lyap(F, -Gm @ Gm.T), F, Gm

def pooled_s(a, Sig, T):     # error when all signals are pooled
    return (-2*a + math.sqrt(4*a*a + 4*T*Sig))/(2*T)

def floor_cont(a, Sig, sig, k, chi, F):
    """smallest V with sup_s sig sqrt(H)(1-sqrt(2k/(V-s))) - chi rho(s) >= F."""
    def Phi(V):
        H = Sig - 2*a*V
        hi = V - 2*k
        if H <= 0 or hi <= 0: return -1e9, None
        obj = lambda s: -(sig*math.sqrt(H)*(1-math.sqrt(2*k/(V-s))) - chi*(Sig-2*a*s)/s**2)
        ss = np.linspace(hi*1e-5, hi*(1-1e-9), 80)
        vs = [obj(x) for x in ss]; j = int(np.argmin(vs))
        r = minimize_scalar(obj, bounds=(ss[max(j-1, 0)], ss[min(j+1, 79)]), method='bounded', options=dict(xatol=1e-13))
        return -r.fun, r.x
    Vs = np.linspace(2*k*(1+1e-6), Sig/(2*a)*(1-1e-9), 500)
    prev = None
    for V in Vs:
        if Phi(V)[0] >= F:
            if prev is None: return V, Phi(V)[1]
            V = brentq(lambda v: Phi(v)[0]-F, prev, V, xtol=1e-13)
            return V, Phi(V)[1]
        prev = V
    return None, None

def part1():
    print("== Part 1: independent signals ==")
    a, Sig, sig, nu = .25, 1.0, 1.0, .5
    rows = []; maxres = dict(cov=0, gain=0, fb=0, G=0)
    for N, ts in itertools.product((2, 3, 5, 10), (0.05, 0.3, 1.3, 6.0, 30.0)):
        e = Indep(a, Sig, sig, nu, N, ts)
        C, F, Gm = e.full_cov()
        E = C[1:, 1:]
        r = max(abs(np.diag(E)-e.Om).max(), abs(E[~np.eye(N, dtype=bool)]-e.c*e.Om).max(),
                abs(C[0, 0]-e.V), abs(C[0, 1:]-e.Om).max())
        check(f"cov N={N} ts={ts}", r < 1e-9); maxres['cov'] = max(maxres['cov'], r)
        Fm, Q, H, Ro, Rm, K = e.filt(ts)
        r = max(abs(Rm[0, 0]-e.G), abs(Rm[0, 1]-e.n*e.c*e.G), abs(K[:, 0]-ts*e.G*np.array([1, e.n*e.c])).max())
        check(f"filter closure N={N} ts={ts}", r < 1e-8); maxres['gain'] = max(maxres['gain'], r)
        val, kfb, P = e.value(ts, e.tc)
        r = max(abs(kfb @ np.array([1, e.n*e.c]) - e.b), abs(val - e.b*e.Om*(1-e.xi)))
        check(f"best response N={N} ts={ts}", r < 1e-7); maxres['fb'] = max(maxres['fb'], r)
        check(f"ranges N={N} ts={ts}", 0 < e.c < 1/(N+1) and 0 < e.xi < .5 and e.k > 0 and e.chi > 0)
        h = ts*1e-4
        d = (e.value(ts+h, e.tc)[0] - e.value(ts-h, e.tc)[0])/(2*h)
        r = abs(d/e.chi-1); check(f"G formula N={N} ts={ts} {d} {e.chi}", r < 1e-5); maxres['G'] = max(maxres['G'], r)
        check(f"closed form G N={N} ts={ts}", e.res_closed < 1e-8)
        # precision deviations (capacity re-optimised)
        base = e.payoff(ts) - e.chi*ts
        dev = max(e.payoff(ts*m) - e.chi*ts*m for m in (1e-3, .05, .2, .5, .8, .95, 1.05, 1.25, 2, 4, 10, 40))
        if e.u_net > 0:
            check(f"no precision deviation N={N} ts={ts}", dev <= base + 1e-9*max(1, abs(base)))
        else:    # research does not pay for itself: a profitable deviation must exist
            check(f"profitable deviation when rent<0 N={N} ts={ts}", dev > base + 1e-6)
        check(f"payoff at equilibrium N={N} ts={ts}", abs(base - e.u_net) < 1e-7)
        rows.append(e)
    print("max residuals", maxres)
    # passivity (no manipulation) on a frequency grid
    for e in rows:
        a1, kz, g, b, lam = e.a1, e.kz, e.g, e.b, e.lam
        om = np.r_[0, np.logspace(-4, 5, 400)]
        s = e.nu/2 + 1j*om
        Hf = lam*(s+kz-g*b)/((s+a1)*(s+kz)+lam*b*b*g)
        check("passive", Hf.real.min() > 0 and kz > g*b)
    # floor comparison
    print(" N   tau_s      k          chi        V       s_pool   g_own     u_net    Vbind   V/Vb   research share")
    table = []
    for e in rows:
        T = e.N*e.ts
        sp = pooled_s(e.a, e.Sig, T)
        check("s_pool<G", sp <= e.G+1e-12)
        F = e.N*e.u_net
        if F <= 0:
            table.append((e, sp, None)); print(f"{e.N:2d} {e.ts:6.2f} {e.k:10.3e} {e.chi:10.3e} {e.V:8.4f} {sp:8.4f} {e.Om:8.4f} {e.u_net:9.2e}  no rent"); continue
        Vb, sJ = floor_cont(e.a, e.Sig, e.sig, e.k, e.chi, F)
        check("above floor", Vb is not None and e.V >= Vb-1e-9)
        share = (sp - sJ)/(e.V - Vb)
        table.append((e, sp, (Vb, sJ, share)))
        print(f"{e.N:2d} {e.ts:6.2f} {e.k:10.3e} {e.chi:10.3e} {e.V:8.4f} {sp:8.4f} {e.Om:8.4f} {e.u_net:9.2e} {Vb:8.4f} {e.V/Vb:6.3f} {share:7.3f}  sJ={sJ:.4f}")
    large_precision()
    return table

def large_precision():
    print(" large-precision limit")
    for N in (2, 3, 4, 5, 10):
        xi = 3*(N-1)/(4*(2*N-1))
        th = (N-1)*(10*N*N-4*N+1)/(8*N*N*(N+1)*(2*N-1))
        rent = (-6*N**3+22*N**2-N+1)/(8*N*N*(N+1)*(2*N-1))
        e = Indep(.25, 1., 1., .5, N, 1e10)
        r = max(abs(e.xi-xi), abs(e.chi*e.ts-th), abs(e.u_net-rent),
                abs(e.V*math.sqrt(N*e.ts)-2), abs(e.b/math.sqrt(e.ts)-(N+1)/(2*math.sqrt(N))), abs(e.lam-1))
        check(f"limit constants N={N}", r < 3e-5)
        check(f"rent sign N={N}", (rent > 0) == (N <= 3))
        msg = f" N={N}: xi={xi:.6f} chi*ts={th:.6f} rent={rent:.6f} err={r:.1e}"
        if rent > 0:
            kap = 4*xi*xi/(math.sqrt(N)*(N+1)); ch = N*rent
            def M(v):
                r_ = minimize_scalar(lambda y: math.sqrt(2*kap/(v-y))+th/y**2, bounds=(1e-6, v-2*kap-1e-12),
                                     method='bounded', options=dict(xatol=1e-13))
                return 1-r_.fun-ch, r_.x
            v = brentq(lambda v: M(v)[0], 2*kap+2e-2, 20, xtol=1e-14); y = M(v)[1]
            veq, seq = 2/math.sqrt(N), 1/math.sqrt(N)
            msg += f"  V/Vfloor={veq/v:.4f} research share={(seq-y)/(veq-v):.4f}"
        print(msg)

# ==== Part 2
def path_quantities(E, N, s, st, tau):
    g = st['g']; io = E.iota(s)
    gam = E.al2*g[:-1] + io; gg = g[1:]
    y = 1 - gg/gam; beta = np.sqrt(E.S*(gam-gg)/(gam*gg)); lam = y/beta
    th = 1 - y*(N-1)/N
    return gam, y, lam, th, beta/N

def form_top(E, lam, th, K=250):
    """largest eigenvalue of the quadratic form (NM) truncated to K periods, weighted norm."""
    L = np.r_[lam, np.full(max(0, K-len(lam)), lam[-1])][:K]
    Th = np.r_[th, np.full(max(0, K-len(th)), th[-1])][:K]
    W = np.zeros((K, K)); X = np.eye(K)          # w_t as linear map of x
    w = np.zeros(K); M = np.zeros((K, K))
    for t in range(K):
        row = Th[t]*w - L[t]*X[t]
        M += E.q**t * 0.5*(np.outer(X[t], row) + np.outer(row, X[t]))
        w = E.al*row
    D = E.q**(-np.arange(K)/2)
    return np.linalg.eigvalsh(D[:, None]*M*D[None, :])[-1]

def part2():
    print("== Part 2: unseasoned path ==")
    a, Sig, sig, D, nu = .25, 1.0, 1.0, .1, .5
    for k, N, s in [(0.1, 6, 0.75545), (0.1, 1, 0.53), (0.1, 3, 0.7), (0.02, 4, 0.8), (0.3, 2, 0.6), (0.01, 2, 0.5)]:
        E = Econ(a, Sig, sig, D, nu, 0.02, k, 0.01)
        g0 = E.V0 - s
        T = Transition(E, N, s, g0)
        st = T.solve(); tau = st['tau']
        gam, y, lam, th, z = path_quantities(E, N, s, st, tau)
        A = st['A'][1:len(y)+1]
        ybox = N/(N+1); Abar = 1/(4*tau*(1-E.c1))
        phi = 1-y
        check("box y", y.min() > 0 and y.max() < ybox)
        check("box A", A.min() > 0 and A.max() <= Abar+1e-12)
        check("tau z bound", (tau*z <= phi/2+1e-12).all())
        ident = th*(phi-2*tau*z)/2
        check("lam A identity", np.abs(lam*A - ident)[:-1].max() < 1e-8)
        lc = (E.c1*lam[:-1]/lam[1:] - (2-th[:-1]**2)).max()
        top = form_top(E, lam, th)
        check(f"certificate N={N} k={k}", lc < 0)
        check(f"no manipulation N={N} k={k}", top <= 1e-10)
        g0n = [g0]
        for t in range(1, T.K):
            g0n.append(E.al2*g0n[-1]+E.iota(s))
        gam0 = E.al2*np.array(g0n)+E.iota(s)
        Gam0 = (1-E.q)*np.sum(E.q**np.arange(T.K)*gam0)
        check("necessary condition", Gam0 > 2*k and (gam <= gam0+1e-12).all())
        print(f" N={N} k={k}: tau={tau:.4f} T={st['T']:.4f} V={st['V']:.5f} y_max={y.max():.3f} max(c1 lam_t/lam_t+1 -(2-th^2))={lc:.4f} form_top={top:.2e} Gamma0={Gam0:.3f}")
    # approach to the boundary k -> Gamma0/2
    E0 = Econ(a, Sig, sig, D, nu, 0.02, 0.1); s = 0.75
    Gam0 = E0.V0 - s
    for frac in (0.5, 0.8, 0.95):
        k = frac*Gam0/2
        E = Econ(a, Sig, sig, D, nu, 0.02, k)
        T = Transition(E, 3, s, E.V0-s); st = T.solve()
        gam, y, lam, th, z = path_quantities(E, 3, s, st, st['tau'])
        lc = (E.c1*lam[:-1]/lam[1:]-(2-th[:-1]**2)).max()
        check(f"near boundary {frac}", lc < 0 and y.min() > 0)
        print(f" k={k:.4f}={frac}*Gamma0/2: tau={st['tau']:.3f} tau*z_1={st['tau']*z[0]:.3f} cert={lc:.3f}")
    # random solutions of the truncated system for fixed tau, from large priors
    rng = np.random.default_rng(1)
    worst = -9; topw = -9
    for _ in range(25):
        a = math.exp(rng.uniform(math.log(.05), math.log(1))); D = math.exp(rng.uniform(math.log(.03), math.log(.5)))
        nu = math.exp(rng.uniform(math.log(.2), math.log(3))); N = int(rng.integers(1, 6))
        k = 10**rng.uniform(-3, -0.5); E = Econ(a, 1.0, 1.0, D, nu, .02, k)
        s = rng.uniform(.1, .7)*E.V0; g0 = rng.uniform(.3, 4)*E.V0
        T = Transition(E, N, s, g0)
        try:
            tau = math.exp(rng.uniform(math.log(.03), math.log(3)))
            st = T.stats(tau)
        except (RuntimeError, ValueError):
            continue
        gam, y, lam, th, z = path_quantities(E, N, s, st, tau)
        worst = max(worst, (E.c1*lam[:-1]/lam[1:]-(2-th[:-1]**2)).max())
        topw = max(topw, form_top(E, lam, th, 200))
        check("rand box", y.max() < N/(N+1) and (tau*z <= (1-y)/2+1e-12).all())
    print(f" random economies: worst certificate margin {worst:.4f}, worst form eigenvalue {topw:.2e}")

if __name__ == "__main__":
    part1(); part2()
    print(f"{N_CHECK[0]} checks, {len(FAIL)} failures")
    raise SystemExit(1 if FAIL else 0)
