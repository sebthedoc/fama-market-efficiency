"""Floating-point checks of the uniqueness module (label prefix uq). Units iota = 1.
Usage: verify_uniqueness.py [workers]. Independent of uq_certificates.py, which holds the exact proofs."""
import sys, math, time
from multiprocessing import Pool
import numpy as np
from rtu_core import fwd, quantities, manifold, stationary, exit_code
from scipy.linalg import solve_banded

def lnA(P, gam, y):
    N = P[0]; phi, eta, r, psi = quantities(P, gam, y)
    return math.log((1+eta)*phi**2*(1-r)/math.sqrt(y*phi*gam))

def coeff(P, gam, y):
    """P, Q, R, R^-, J, c0, M, theta(t), n, r"""
    N = P[0]; phi, eta, r, psi = quantities(P, gam, y)
    n = y/phi; e = 1/(2*n); R = r/psi; Rm = r/(1-r); p0 = (1+n)/(N*psi); q0 = 2-(1+n)/(N+n)
    PP = e+R*(1+e)+p0; Q = e+Rm*(1+e)+q0
    return PP, Q, R, Rm, p0+(R-1)*q0, Q-.5*(1-Rm), PP-.5*(1-R), (gam-1)/gam, n, r

def draw(rng, k):
    N = int(rng.choice([1, 2, 2, 3, 4, 10, 50]))
    lo = -5 if k % 2 else -2.5
    al2, q = (float(1-10**rng.uniform(lo, -.02)) for _ in range(2))
    return (N, al2, q, float(10**rng.uniform(-7, 4)))

def kap(N, n, r):
    return max(0., .75-1.5*r-n) if N == 2 else 0.

def job(a):
    kind, seed = a
    rng = np.random.default_rng(seed); t0 = time.time(); out = {}
    def rec(k, m):               # m >= 0 expected
        c = out.setdefault(k, [0, 0, math.inf]); c[0] += 1; c[1] += (not m >= 0); c[2] = min(c[2], m)
    if kind == 'jac':
        while out.get('jac', [0])[0] < 300:
            P = draw(rng, 0); gam = 1+10**rng.uniform(-1, 2); N = P[0]; y = rng.uniform(.05, .8)*N/(N+1)
            psi = quantities(P, gam, y)[3]
            if psi < .05: continue
            PP, Q, R, Rm, J, c0, M, th, n, r = coeff(P, gam, y)
            D = np.array([[th*Q, 1], [th*J/2, M]])/c0
            f = lambda g_, y_: (math.log((g_-1)/P[1]), lnA(P, g_, y_))
            h = 1e-5
            def img(g_, y_):
                s = fwd(P, g_, y_); return np.array(f(*s))
            cols0, cols1 = [], []
            for dg, dy in ((h*gam, 0), (0, h*y*(1-y))):
                if gam-abs(dg) <= 1: break
                cols0.append((np.array(f(gam+dg, y+dy))-np.array(f(gam-dg, y-dy)))/2/h)
                cols1.append((img(gam+dg, y+dy)-img(gam-dg, y-dy))/2/h)
            if len(cols0) < 2: continue
            num = np.array(cols1).T@np.linalg.inv(np.array(cols0).T)
            rec('jac', 1e-4-np.max(abs(num-D)/(1+abs(D))))
        return out
    k = 0
    while time.time()-t0 < 38:
        k += 1; P = draw(rng, k); N, al2, q, chi = P
        if kind == 'switch':
            try: (gs, ys), ch = stationary(P)
            except Exception: continue
            rec('one stationary state', 0 if ch == 1 else -1)
            for g1 in (1+1e-3, 1+(gs-1)*rng.uniform(.1, .9), gs*10**rng.uniform(0, 5)):
                ycap = N/(N+1); lo, hi = 0., ycap
                grid = np.concatenate([np.linspace(0, 1, 42)[1:-1], np.logspace(-9, -2, 12)])*ycap; grid.sort()
                ex = [exit_code(P, g1, float(y), ys, steps=400) for y in grid]
                ex = [e for e in ex if e]
                rec('exit side switches at most once', 1-sum(1 for a_, b_ in zip(ex, ex[1:]) if a_ != b_))
            continue
        try: orbs, st, w, ch = manifold(P, nstart=1, maxsteps=400, gmax=1e10)
        except Exception: continue
        for o in orbs:
            if len(o) < 6: continue
            desc = o[0][0] > st[0]; sg = 1 if desc else -1
            g = np.array([(s[0]-1)/al2 for s in o]+[o[-1][0]*(1-o[-1][1])])
            rec('g monotone (N%s)' % ('>=2' if N > 1 else '=1'), float(np.min(sg*(g[:-1]-g[1:])/g[1:]))+1e-12)
            c = [coeff(P, *s) for s in o]
            v = np.array([0., 1.]); ok = math.inf
            for t in range(len(o)-1):
                PP, Q, R, Rm, J, c0, M, th, n, r = c[t]
                if N != 2: rec('J>0 on solutions, N=1' if N == 1 else 'J>0 on solutions, N>=3', J)
                elif 4*n+6*r < 3:
                    d = 1-q*c[t+1][7]; rec('N=2: 1-q theta < h inside the triangle', n*(n+r)/((1-r)*(2+n))-d)
                    rec('N=2: descending inside the triangle', 0. if desc else -1.)
                else: rec('N=2: J>0 outside the triangle', J)
                v = np.array([[th*Q, 1], [th*J/2, M]])@v/c0; v /= np.max(abs(v))
                k1 = kap(N, c[t+1][8], c[t+1][9]); ok = min(ok, v[0], v[1]+k1*v[0])
            rec('tangent stays in the cone', ok)
            # comparative statics in tau
            cc = c+[coeff(P, *st)]*120; T = len(cc)-1; a = np.array(cc)
            A = (a[:, 0]*a[:, 7])[:T]; C = a[1:, 5]; B = a[:T, 6]+(a[:, 1]*a[:, 7])[1:]; f = a[:T, 2]-a[1:, 3]
            ab = np.zeros((3, T)); ab[1] = B; ab[0, 1:] = -C[:-1]; ab[2, :-1] = -A[1:]; ab[1, -1] -= C[-1]
            G = solve_banded((1, 1), ab, f); X = a[:T, 7]*np.r_[0, G[:-1]]-G; y = a[:T, 8]/(1+a[:T, 8])
            rec('U2 pointwise: d ln(tau^2 eta_t)/d ln tau > 0', float(np.min(2+X[:len(o)]/y[:len(o)])))
            rec('U2 pointwise: d g_t/d tau >= 0', float(np.min(G[:len(o)]))+1e-12)
    return out

if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    jobs = [('path', 1), ('path', 2), ('switch', 3), ('path', 4), ('jac', 5)]
    tot = {}
    with Pool(W) as p:
        for o in p.imap_unordered(job, jobs):
            for k, c in o.items():
                d = tot.setdefault(k, [0, 0, math.inf]); d[0] += c[0]; d[1] += c[1]; d[2] = min(d[2], c[2])
    bad = 0
    for k in sorted(tot):
        n, f, m = tot[k]; bad += f; print('%s %-48s cases %7d  failures %d  smallest margin %.3g' % ('PASS' if not f else 'FAIL', k, n, f, m))
    print('total failures', bad)
    raise SystemExit(0 if not bad else 1)
