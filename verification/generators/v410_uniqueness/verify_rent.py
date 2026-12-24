"""Floating-point checks of uniqueness_rent.tex on computed solutions (units iota = 1). Independent of the certificates.
Each branch of the stable manifold is a solution; the derivative in ln(tau) at fixed g_0 is found from a linear
boundary value problem and the storage identity is then evaluated term by term.
Branches whose relaxation time is too long for this method are only counted here; slow_relaxation.py solves them.
Usage: verify_rent.py [workers] [seconds]"""
import sys, math, time
from multiprocessing import Pool
import numpy as np
from scipy.linalg import solve_banded
from rtu_core import manifold

def draw(rng, k):
    N = int(rng.choice([1, 2, 2, 2, 3, 3, 4, 5, 10, 50])); lo = (-2.5, -5, -9)[k % 3]
    al2, q = (float(1-10**rng.uniform(lo, -.02)) for _ in range(2))
    return (N, al2, q, float(10**rng.uniform(-7, 4)))

def relax(P, gam, y):
    """number of dates after which the stable multiplier of the stationary state has decayed by exp(-25)"""
    N, al2, q, chi = P; n = y/(1-y); r = math.sqrt(chi*n/gam)*(1+n); psi = 1-n/N-r; e = 1/(2*n); R = r/psi; Rm = r/(1-r)
    PP = e+R*(1+e)+(1+n)/(N*psi); Q = e+Rm*(1+e)+2-(1+n)/(N+n); c0 = Q-.5*(1-Rm); M = PP-.5*(1-R); vt = 1-1/gam
    b = vt*Q+M; mu = 2*vt*PP/(b+math.sqrt(b*b-4*c0*vt*PP)); return 25/max(-math.log(mu), 1e-300)

def branch(P, o, rec):
    N, al2, q, chi = P; c = 1-1/N; o = np.array(o); o = o[(o[:, 0] > 1+1e-9)]
    if len(o) < 8: return
    L = relax(P, *o[-1])
    if L > 60000: rec('(skipped: relaxation too slow)', 0.); return
    o = np.vstack([o, np.repeat(o[-1:], int(L)+2, 0)])
    gam, y0 = o.T; n = y0/(1-y0); r = np.sqrt(chi*n/gam)*(1+n); eta = n/N; psi = 1-eta-r
    if psi.min() < 1e-12 or r.min() < 1e-9: return
    ph = 1/(1+n); y = n*ph; th = (1+eta)*ph; vt = 1-1/gam; e = 1/(2*n); X = (1-r)/r
    R = r/psi; Rm = r/(1-r); pp = (1+n)/(N*psi); q0 = 2-(1+n)/(N+n); PP = e+R*(1+e)+pp; Q = e+Rm*(1+e)+q0; c0 = Q-.5*(1-Rm)
    T = len(n)
    # tridiagonal system for G_t = d ln g_t/dh, h = ln tau: B_{t+1} from the state t equals B from the state t+1
    # B_t = 2 c0 u_t-(1-R^-)v_t-R^-, B_{t+1} = 2 P u_t-(1-R)(u_t+v_t)-R, u_t=(G_t-vt G_{t-1})/2, v_t=vt G_{t-1}/2
    A = np.zeros((3, T)); b = np.zeros(T)
    for i in range(T-1):          # equation i: unknowns G_{i-1}, G_i, G_{i+1}
        A[2, i-1] += (-PP[i]*vt[i]) if i else 0.
        A[1, i] += PP[i]-.5*(1-R[i])+vt[i+1]*(c0[i+1]+.5*(1-Rm[i+1]))
        A[0, i+1] += -c0[i+1]
        b[i] = R[i]-Rm[i+1]
    # terminal condition: derivative of the stationary state (constant G)
    i = T-1; A[1, i] = 1.
    den = -PP[i]*vt[i]+PP[i]-.5*(1-R[i])+vt[i]*(c0[i]+.5*(1-Rm[i]))-c0[i]; b[i] = (R[i]-Rm[i])/den
    G = solve_banded((1, 1), A, b); Gm = np.r_[0, G[:-1]]
    u = (G-vt*Gm)/2; v = vt*Gm/2; p = u/y
    D = (1-vt[1:])*0+vt[1:]        # vartheta at t+1
    s = slice(0, T-1); X1 = X[1:]; n1 = n[1:]; rho = X[s]*0+((1-eta[s])*(1+X[s])-1)/X1
    desc = gam[-1] <= gam[0]
    def Gst(n, X):
        ph = 1/(1+n); b_ = c/2+(1+X)*(n/N-c*ph); return (b_+c*c*n*ph/4+(.5*n*ph*(1+X) if (N == 2 and desc) else 0))/((1+n/N)*ph)
    H = X if N == 1 else Gst(n, X)
    Om = v*(1+eta)*(2*c0*X*u-H*v-1); w = q**np.arange(T)
    form = (n*(1-p))[s]+q*Om[1:]-Om[s]
    a = 1+X/n+(1+X)*(1+2*n)/N; b0 = c/2+(1+X)*(eta-c*ph)
    be = 1-rho*((1-D)*X1+D*(1+H[1:]))
    f2 = (y*(1-u/y-c*v/2)**2)[s]+(be+a[s])*u[s]**2+2*(be+b0[s])*u[s]*v[s]+(be+(th*H-c*c*y/4)[s])*v[s]**2
    sc = 1+abs(form)+abs(Om[1:])+abs(Om[s])
    rec('step identity', 1e-6-np.max(abs(form-f2*(1+n[s]))/sc))
    A3 = be+a[s]; C3 = be+(th*H-c*c*y/4)[s]; B3 = be+b0[s]
    rec('remainder form nonnegative', np.min((A3*C3-B3**2)/(1+A3*abs(C3)+B3**2))+1e-10); rec('A positive', A3.min())
    lhs = np.sum(w*n*(1-p)); rhs = np.sum(w[s]*form)+w[-1]*(n[-1]*(1-p[-1])-Om[-1])
    rec('telescoped sum', 1e-7-abs(lhs-rhs)/(1+abs(lhs)))
    full = lhs+w[-1]*q/(1-q)*n[-1]*(1-p[-1])     # the state after the last date is stationary
    rec('k increasing in tau', full/np.sum(np.r_[w*n, w[-1]*q/(1-q)*n[-1]]))
    if N >= 2:
        tol = 1e-9; dr = (r[1:]-r[:-1]) if desc else (r[:-1]-r[1:]); rec('r monotone, '+('desc' if desc else 'asc'), dr.min()+tol)
        ze = (1-eta)*(1+X)-1
        if not desc: rec('asc: zeta<=phi theta X', np.min(ph*th*X-ze)+tol)
        if N == 2 and desc: rec('N=2 desc: outside V', np.min(np.where(n[s] <= .125, n[s]-9*(1-D)*(X[s]-1), 1.))+tol)
        if N >= 3 or desc: 
            g = .5*y*(1+X) if (N == 2) else 0*X; F = (be+b0[s]+g[s]-(g*g/(a-b0+g))[s]); rec('F>0, N%s, %s'%('=2' if N == 2 else '>=3', 'desc' if desc else 'asc'), F.min())

def job(a):
    seed, sec = a; rng = np.random.default_rng(seed); t0 = time.time(); out = {}
    def rec(k, m):
        c = out.setdefault(k, [0, 0, math.inf]); c[0] += 1; c[1] += (not m >= 0); c[2] = min(c[2], float(m))
    k = 0
    while time.time()-t0 < sec:
        k += 1; P = draw(rng, k)
        try: orbs, st, w, ch = manifold(P, nstart=1, maxsteps=400, gmax=1e12)
        except Exception: continue
        for o in orbs: branch(P, o, rec)
    return out
if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 5; sec = float(sys.argv[2]) if len(sys.argv) > 2 else 40; tot = {}
    with Pool(W) as p:
        for o in p.imap_unordered(job, [(100+i, sec) for i in range(W)]):
            for k, (a, b, m) in o.items():
                c = tot.setdefault(k, [0, 0, math.inf]); c[0] += a; c[1] += b; c[2] = min(c[2], m)
    for k in sorted(tot): print('%-34s branches %6d  failures %d  smallest margin %.3g'%(k, *tot[k]))
    print('failures:', sum(v[1] for v in tot.values()))
