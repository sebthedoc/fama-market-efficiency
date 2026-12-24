"""Checks for the section on waiting in general. Floating point, fixed seeds. About ten seconds."""
import numpy as np
from math import sqrt
from scipy.integrate import solve_bvp, quad, solve_ivp
fails = 0
def chk(n, a, b, tol):
    global fails; ok = abs(a-b) <= tol; fails += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {n}: {a:.5f} vs {b:.5f} (tol {tol:.2g})")
print("== reputation game")
r = kH = 1.; kL = 1.5; o1, o2, o0 = .25, 4., 1.
pr = lambda o: o/(1+o)
v1, v2 = pr(o1)/r, pr(o2)/r
sol = solve_bvp(lambda v, y: np.vstack([y[1], 2/kH**2*(pr(y[0])-r*v)*y[1]]),
                lambda a, b: np.array([a[0]-o1, b[0]-o2]),
                np.linspace(v1, v2, 200), np.vstack([np.linspace(o1, o2, 200), np.full(200, (o2-o1)/(v2-v1))]), tol=1e-10, max_nodes=100000)
vv = np.linspace(v1, v2, 4001); O, dO = sol.sol(vv)
V0 = np.interp(o0, O, vv); X = kH*dO/O
print(f"   bvp status {sol.status}, V(o0)={V0:.5f}, X in [{X.min():.4f}, {X.max():.4f}], min of pi-rV={np.min(pr(O)-r*vv):.2e}")
# independent residual of rV = pi + kH^2/2 V''/V'^2 by differences in o
g = np.linspace(o1, o2, 2001); V = np.interp(g, O, vv); from scipy.interpolate import CubicSpline
cs = CubicSpline(O, vv); res = r*cs(g)-pr(g)-.5*kH**2*cs(g, 2)/cs(g, 1)**2
chk("ODE residual", np.abs(res[5:-5]).max(), 0, 1e-4)
def sim(acts, k, N, seed, h):
    rg = np.random.default_rng(seed); l = np.full(N, np.log(o0)); on = np.ones(N, bool); pay = np.zeros(N); t = 0.
    lo, hi = np.log(o1), np.log(o2); Xl = lambda l: np.interp(np.exp(l), O, X); acc = np.zeros(N)
    while on.any() and t < 12:
        x = Xl(l[on]); a = x if acts else 0*x; oo = np.exp(l[on])
        pay[on] += np.exp(-r*t)*h*(pr(oo)-k*np.abs(a))
        z = rg.standard_normal(on.sum())
        ln = l[on]+x*(a*h+sqrt(h)*z)-.5*x*x*h
        # Brownian-bridge test for a crossing inside the step
        s2 = x*x*h; u1, u2 = rg.random(on.sum()), rg.random(on.sum())
        up = (ln >= hi) | (u1 < np.exp(np.minimum(0, -2*(hi-l[on])*(hi-ln)/s2)))
        dn = (ln <= lo) | (u2 < np.exp(np.minimum(0, -2*(l[on]-lo)*(ln-lo)/s2)))
        t += h; idx = np.where(on)[0]; l[idx] = ln
        for m, b in ((up & ~dn, o2), (dn & ~up, o1), (up & dn, None)):
            j = idx[m]
            if b is None: b = np.where(ln[m] > .5*(lo+hi), o2, o1)
            pay[j] += np.exp(-r*t)*pr(b)/r; on[j] = False
    pay[on] += np.exp(-r*t)*pr(np.exp(l[on]))/r
    return pay.mean(), pay.std()/sqrt(N)
h = 1/1500; N = 60000
JH, SEH = sim(True, kH, N, 1, h); JL, SEL = sim(False, kL, N, 2, h); JM, SEM = sim(True, kL, N, 3, h)
chk("high type", JH, V0, 4*SEH+2e-3); chk("passive low type", JL, V0, 4*SEL+2e-3)
print(f"   imitating low type {JM:.5f} (se {SEM:.5f}); below V: {JM < V0}"); fails += not JM < V0
print("== convex cost: value against passive value plus price of waiting")
lam = .8
s = solve_ivp(lambda t, y: [(1-2*lam*y[0])**2/2, lam**2*y[0]], (0, 1), [0, 0], rtol=1e-11, atol=1e-13, dense_output=True)
A = lambda tau: s.sol(tau)[0]; LQV = s.y[0, -1]+s.y[1, -1]
LQR = quad(lambda t: .5*(1-2*lam*A(1-t))**2*(1+lam**2*t), 0, 1)[0]
chk("quadratic cost", LQR, LQV, 1e-7)
print("== entropy bound for Gaussian tails: x=b B on [0,1], sigma_z=1, exact Gaussian formulas")
worst = 0.
for b in (-2., -1., -.5, .3, .6, 1.5):
    # under silence dB = -b B dt + d(beta): variance (1-exp(-2bt))/(2b); entropy = half the integral of b^2 var
    h1 = .5*b*b*quad(lambda t: (1-np.exp(-2*b*t))/(2*b), 0, 1)[0]
    for al in np.linspace(.02, .98, 49)/(2*b*b):
        K = -.5*np.log(1-2*al*b*b); worst = max(worst, h1/(K*np.expm1(1/(2*al))))
print(f"   largest ratio entropy / bound = {worst:.4f} (must be below 1)"); fails += not worst < 1
print("VALUES", dict(V0=f"{V0:.4f}", XMIN=f"{X.min():.3f}", XMAX=f"{X.max():.3f}", JH=f"{JH:.4f}", SEH=f"{SEH:.4f}", JL=f"{JL:.4f}", SEL=f"{SEL:.4f}", JM=f"{JM:.4f}", SEM=f"{SEM:.4f}", LQV=f"{LQV:.6f}", LQR=f"{LQR:.6f}"))
print("failures:", fails)
raise SystemExit(fails > 0)
