"""Rent k and its elasticity in tau for economies with very slow relaxation (units iota=1).
Method: the share on the stable manifold, z(x)=ln y at x=ln gamma, is a Chebyshev interpolant that satisfies the step equation
at the nodes of an interval joining ln gamma_1 and ln gamma* (Newton, 260 bits). The discounted sum solves the linear equation
s(x)=(1-q) chi n/2 + q s(x'). No time stepping, no terminal condition, no linearised system: the elasticity is a symmetric
difference of k in ln tau at fixed gamma_1. A closed form for paths that start at the stationary state is a second check.
Usage: slow_relaxation.py [workers]   (reads slow_cases.json, writes slow_relaxation.csv)"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys, json, math, csv
from multiprocessing import Pool
from flint import arb, arb_mat, ctx
ctx.prec = 260
A = lambda x: arb(x)
mid = lambda x: arb(x.mid())
HALF = arb(1)/2

def fr(P, gam, y):
    N, al2, q, chi = P; n = y/(1-y); r = (chi*n/gam).sqrt()*(1+n); return n, r, 1-n/N-r

def stat(P):
    """stationary state by bisection on n: psi = alpha^2 q theta phi (1-r)"""
    N, al2, q, chi = P; lo, hi = A(0), A(N)
    def f(n):
        g = 1/(1-al2/(1+n)); r = (chi*n/g).sqrt()*(1+n); return 1-n/N-r-al2*q*(1+n/N)/(1+n)**2*(1-r)
    for _ in range(300):
        m = mid((lo+hi)/2)
        if f(m) > 0: lo = m
        else: hi = m
    n = mid((lo+hi)/2); return 1/(1-al2/(1+n)), n/(1+n)

def res(P, x, z, zp, xp):
    """logarithm of the step equation; zp = z(xp)"""
    N, al2, q, chi = P; g, y, gp, yp = x.exp(), z.exp(), xp.exp(), zp.exp()
    n, r, psi = fr(P, g, y); n1, r1, _ = fr(P, gp, yp)
    if not (psi > 0 and r1 < 1): raise ValueError('left the admissible set')
    return psi.log()-(al2*q*(1+n1/N)/(1+n1)**2*(1-r1)).log()-HALF*((y*(1-y)*g)/(yp*(1-yp)*gp)).log()

class Cheb:
    def __init__(s, a, b, d):
        s.d = d; pi = arb.pi(); s.t = [mid((pi*(d-j)/d).cos()) for j in range(d+1)]; s.a, s.b = a, b
        s.x = [mid(a+(b-a)*(t+1)/2) for t in s.t]; s.x[0], s.x[-1] = a, b
        s.w = [A((-1)**j)*(HALF if j in (0, d) else 1) for j in range(d+1)]
    def row(s, x):
        for j, xj in enumerate(s.x):
            if x == xj or abs(float((x-xj))) == 0: return [A(int(i == j)) for i in range(s.d+1)]
        c = [w/(x-xj) for w, xj in zip(s.w, s.x)]; t = sum(c, A(0)); return [mid(v/t) for v in c]

def manifold(P, x1, d, xs, zs):
    """nodes on [x1, xs] in some order; Newton from a linear or continued guess"""
    N, al2, q, chi = P; eps = A(10)**-30
    # slope at the stationary state from the invariance equation: res linearised, smaller root
    X = lambda x, z: (al2*(1-z.exp())*x.exp()+1).log()
    R = lambda dx, dz, dzp: res(P, xs+dx, zs+dz, zs+dzp, X(xs+dx, zs+dz))
    Rx = (R(eps, A(0), A(0))-R(-eps, A(0), A(0)))/(2*eps); Rz = (R(A(0), eps, A(0))-R(A(0), -eps, A(0)))/(2*eps); Rp = (R(A(0), A(0), eps)-R(A(0), A(0), -eps))/(2*eps)
    Xx = (X(xs+eps, zs)-X(xs-eps, zs))/(2*eps); Xz = (X(xs, zs+eps)-X(xs, zs-eps))/(2*eps)
    # Rx+Rz m+Rp m (Xx+Xz m)=0, multiplier Xx+Xz m
    a2, b2, c2 = Rp*Xz, Rz+Rp*Xx, Rx; dd = (b2*b2-4*a2*c2).sqrt(); ms = [mid((-b2+dd)/(2*a2)), mid((-b2-dd)/(2*a2))]
    m = min(ms, key=lambda m: abs(float(Xx+Xz*m))); mu = mid(Xx+Xz*m)
    span = x1-xs; L = abs(float(span)); step = min(L, .4); cur = step; old = None
    while True:
        end = xs+span*A(cur)/A(L) if cur < L else x1
        C = Cheb(mid(end), xs, d)
        z = [zs+m*(x-xs) for x in C.x] if old is None else [mid(sum((p*v for p, v in zip(old[0].row(x), old[1])), A(0))) for x in C.x]
        try:
            for it in range(40):
                F, J = [], []
                for i, (x, zi) in enumerate(zip(C.x, z)):
                    xp = mid(X(x, zi)); row = C.row(xp); zp = mid(sum((p*v for p, v in zip(row, z)), A(0)))
                    f = res(P, x, zi, zp, xp)
                    # d/dz_i including the move of x', and d/dz(x')
                    xq = mid(X(x, zi+eps)); zq = mid(sum((p*v for p, v in zip(C.row(xq), z)), A(0)))
                    dz = (res(P, x, zi+eps, zq, xq)-f)/eps; dp = (res(P, x, zi, zp+eps, xp)-f)/eps
                    F.append([mid(-f)]); J.append([mid(dp*row[j]+(dz if i == j else 0)) for j in range(d+1)])
                D = arb_mat(J).solve(arb_mat(F), algorithm='approx')
                st = max(abs(float(D[i, 0])) for i in range(d+1)); fac = min(1., 1./st) if st else 1.
                z = [mid(v+D[i, 0]*A(fac)) for i, v in enumerate(z)]
                if st < 1e-45: break
            else: raise ValueError('no convergence')
        except (ValueError, ZeroDivisionError):
            step /= 2
            if step < 1e-3*max(L, 1e-12): raise
            cur = (float(abs(old[0].x[0]-xs)) if old else 0)+step; continue
        old = (C, z)
        if cur >= L: break
        cur = min(L, cur+step)
    xp = [mid(X(x, v)) for x, v in zip(C.x, z)]
    lo, hi = sorted((float(x1), float(xs))); assert all(lo-1e-12 <= float(v) <= hi+1e-12 for v in xp)
    return C, z, xp, mu

def rent(P, x1, d):
    N, al2, q, chi = P; g, y = stat(P); xs, zs = mid(g.log()), mid(y.log())
    C, z, xp, mu = manifold(P, x1, d, xs, zs); M, b = [], []
    for i in range(d+1):
        row = C.row(xp[i]); M.append([A(int(i == j))-q*row[j] for j in range(d+1)]); n = fr(P, C.x[i].exp(), z[i].exp())[0]; b.append([(1-q)*chi*n/2])
    s = arb_mat([[mid(v) for v in r] for r in M]).solve(arb_mat([[mid(v[0])] for v in b]), algorithm='approx')
    return mid(s[0, 0]), mu, xs

def solve(P, x1, d):
    h = A(10)**-15; k, mu, xs = rent(P, x1, d)
    up = (P[0], P[1], P[2], P[3]*(2*h).exp()); dn = (P[0], P[1], P[2], P[3]*(-2*h).exp())
    e = (rent(up, x1, d)[0].log()-rent(dn, x1, d)[0].log())/(2*h); return float(k), float(e), mu

def closed(P):
    """elasticity for a path that starts at the stationary state: d ln g_t/dh = G*(1-mu^t)"""
    N, al2, q, chi = P; g, y = stat(P); h = A(10)**-30
    gp = [stat((N, al2, q, chi*(2*s*h).exp()))[0] for s in (1, -1)]
    lg = [((v-1)/al2).log() for v in gp]; Gs = (lg[0]-lg[1])/(2*h); vt = 1-1/g
    xs, zs = mid(g.log()), mid(y.log()); mu = manifold(P, xs+A(10)**-12, 4, xs, zs)[3]
    Gm = Gs*(1-(1-q)*mu/(1-q*mu)); p = (Gm-vt*q*Gm)/(2*y)
    return float(2*(1-p)), mu

def job(c):
    P = (c['N'], A(c['al2']), A(c['q']), A(c['chi'])); out = []
    base = {k: c.get(k) for k in ('group', 'seed', 'draw', 'branch', 'N')}; base.update(one_minus_al2=1-c['al2'], one_minus_q=1-c['q'], chi=c['chi'], gamma_star=c['gstar'], L=c['L'])
    for nm, x1, d in [('as drawn', A(c['gam1']).log(), 8)]+([('gamma_1=1 (g_0=0)', A(0), 0), ('gamma_1=10 gamma*', (A(c['gstar'])*10).log(), 0)] if c['branch'] == 0 else []):
        r = dict(base, start=nm, gamma_1=float(x1.exp()))
        try:
            ks = [solve(P, x1, dd) for dd in ((d, d+4) if d else (28, 40))]
            r.update(k=ks[1][0], elasticity=ks[1][1], resolution_change=max(abs(ks[0][1]-ks[1][1]), abs(ks[0][0]/ks[1][0]-1)))
            if nm == 'as drawn': r['closed_form'] = closed(P)[0]; r['first_version'] = None if c['old'] is None else 2*c['old']
        except Exception as ex: r['error'] = repr(ex)[:80]
        out.append(r)
    return out
if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 5; cs = json.load(open('slow_cases.json')); rows = []
    with Pool(W) as p:
        for o in p.imap(job, cs, chunksize=1): rows += o
    f = ['group', 'seed', 'draw', 'branch', 'N', 'one_minus_al2', 'one_minus_q', 'chi', 'gamma_star', 'L', 'start', 'gamma_1', 'k', 'elasticity', 'resolution_change', 'closed_form', 'first_version', 'error']
    with open('slow_relaxation.csv', 'w') as h: w = csv.DictWriter(h, f); w.writeheader(); w.writerows(rows)
    for st in ('as drawn', 'gamma_1=1 (g_0=0)', 'gamma_1=10 gamma*'):
        R = [r for r in rows if r['start'] == st]; G = [r for r in R if 'k' in r]
        if G: print('%-20s paths %3d solved %3d  elasticity min %.6g max %.6g  not positive %d  largest change with resolution %.2g'%(st, len(R), len(G), min(r['elasticity'] for r in G), max(r['elasticity'] for r in G), sum(r['elasticity'] <= 0 for r in G), max(r['resolution_change'] for r in G)))
        for r in R:
            if 'error' in r: print('   unsolved', r['seed'], r['draw'], r['error'])
    G = [r for r in rows if 'closed_form' in r]
    print('closed form against collocation, largest difference %.2g'%max(abs(r['closed_form']-r['elasticity']) for r in G))
