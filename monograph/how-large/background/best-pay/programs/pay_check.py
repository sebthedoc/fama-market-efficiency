"""Closed forms and numbers of the text. Runs in a few seconds. Units as in the text; L is total loss per unit of time."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.special import k0e, k1e
from scipy.integrate import quad
np.set_printoptions(linewidth=150)
c = lambda V, S, a, s: s*np.sqrt(S-2*a*V)
Lst = lambda V, S, a, s, k: s*np.sqrt(2*k*(S/V-2*a))
Vst = lambda L, S, a, s, k: 2*k*S*s*s/(L*L+4*a*k*s*s)

print("1. FRONTIER, Sigma=1 a=.5 s=1 (V0=1)")
S, a, s = 1., .5, 1.
for k in (.1, .3):
    q = 2*k; Lc = c(2*k, S, a, s)
    print(f"  k={k} L_crit={Lc:.4f} lot switch 2s sqrt(ka)={2*s*np.sqrt(k*a):.4f}")
    for L in (.3, .5, .8, 1., 1.2, 1.5, 2., 3.):
        vs = Vst(L, S, a, s, k); vl = vs if L >= 2*s*np.sqrt(k*a) else 1-L/(4*s*np.sqrt(k*a))
        vp = max(2*k, vs)
        print(f"   L={L:4.1f} V*={vs:.4f} V*lot={vl:.4f} Vprice={vp:.4f} ratio={vp/vs:.4f} formula={max(1,L*L/(S*s*s)+q):.4f}")

print("2. PRICE ONLY WITH A LOT, 2k > V0/2: least mean loss at mean error v, by linear programming over outcomes")
from scipy.optimize import linprog
g = np.concatenate([np.linspace(.02, 1, 1500), [.6, .8]])
for k, v in ((.3, .8), (.4, .9), (.3, .65)):
    LL, cc = Lst(g, S, a, s, k), c(g, S, a, s)
    # each outcome: probability w and revenue w*m, 0<=m<=c, bill L*; minimise mean revenue, revenue >= bill, mean error v
    n = len(g)
    Aub = np.vstack([np.concatenate([LL, -np.ones(n)]), np.hstack([-np.diag(cc), np.eye(n)])])
    r = linprog(np.concatenate([np.zeros(n), np.ones(n)]), Aub, np.zeros(n+1), np.vstack([np.concatenate([np.ones(n), np.zeros(n)]), np.concatenate([g, np.zeros(n)])]), [1, v], method="highs")
    q = 2*k; print(f"   k={k} v={v}: program {r.fun:.5f}, formula c(2k)(V0-v)/(V0-2k) {c(q,S,a,s)*(1-v)/(1-q):.5f}, ratio to lot frontier {r.fun/(4*np.sqrt(k*a)*(1-v)):.4f} formula {1/(2*np.sqrt(q*(1-q))):.4f}")

print("3. WAYS TO PAY, k=.1: V, least loss, top-up rho, rebate per capacity f and ratio, coin bonus alpha and ratio")
k = .1
for V in (.18, .15, .1, .05, .02, .01):
    l = Lst(V, S, a, s, k); u = np.sqrt(2*k/V)
    print(f"   V={V:.2f} L*={l:.4f} rho={u-1:.4f} loss={u*c(V,S,a,s):.4f} | f={k-V/2:.3f} loss={c(V,S,a,s)*(.5+k/V):.4f} ratio={(u+1/u)/2:.4f} | alpha={np.sqrt(2*k-V):.4f} loss={2*k*c(V,S,a,s)/V:.4f} ratio={u:.4f}")

print("4. TWO LEVELS, lam=1, V0=1")
R = lambda V: np.sqrt(1-V)*np.log((1+np.sqrt(1-V))**2/V)
Vh = lambda y: 2*k0e(y)/(k0e(y)+k1e(y)); ii = lambda y: Vh(y)/(2*y)
o = minimize_scalar(lambda t: -ii(np.exp(t))/R(Vh(np.exp(t))), bounds=(-8, 0), method="bounded", options=dict(xatol=1e-10))
y = np.exp(o.x); print(f"   worst bill of the linear rule: y={y:.6f} V={Vh(y):.6f} ratio={np.sqrt(-o.fun):.6f}")
for y in (.01, .3, 3.):   # stationary law of the filter, direct
    f = lambda q, n: (1-q*q)**(n-2)*np.exp(-2*y/(1-q*q)); I0, I1 = (quad(f, -1, 1, args=(j,))[0] for j in (0, 1))
    ph = quad(lambda q: f(q, 0)*2*q*np.arctanh(q), -1, 1)[0]/I0
    print(f"   y={y}: Vhat {Vh(y):.8f} direct {I1/I0:.8f}; i {ii(y):.8f}, mean of R(v) {ph:.8f}")
qt = brentq(lambda q: q/(1-q*q)-3*np.arctanh(q), .5, .99); Vt = 1-qt*qt
print(f"   lot tangent V={Vt:.6f}, R={R(Vt):.6f}")
sl = np.sqrt(R(Vt))/(1-Vt)
for r in (.1, .5, 1., 2., 4., 8.):
    vs = brentq(lambda V: R(V)-r, 1e-9, 1-1e-12); vl = vs if vs <= Vt else 1-np.sqrt(r)/sl
    print(f"   L^2/(4ks^2)={r}: V*={vs:.5f} with lot {vl:.5f}; normal news of the same a, Sigma: {4/(2*r+4):.5f} lot {4/(2*r+4) if r>=2 else 1-np.sqrt(r/8):.5f}")
print("   chain check of the lower bound: least phi_delta-phi over v (0 as delta->0)")
h = lambda q: np.log(2)-.5*((1+q)*np.log1p(q)+(1-q)*np.log1p(-q))
v = np.linspace(.01, .999, 500); q = np.sqrt(1-v)
for d in (1e-2, 1e-3, 1e-4): print("     delta", d, "max|diff|", np.abs((h(np.exp(-2*d)*q)-h(q))/d-R(v)).max())

print("5. DELAYED PRICE MATCH, normal news Sigma=1 a=.5 s=1 k=.1")
def push(V, h, S=1., a=.5, s=1.):
    g = np.sqrt(S-2*a*V)/s; R2 = S/V-2*a; de = a+R2; gam = 1-np.exp(-R2*h); rho = (np.sqrt(2*k/V)-1)/gam
    w = np.concatenate([np.linspace(0, 40, 200001), np.linspace(40, 4000, 2000001)])/h; F = g*(rho*np.exp(a*h)*(de*np.cos(w*h)+w*np.sin(w*h))-(1+rho)*de)/(de*de+w*w)
    i = F.argmax(); Tm = c(V, S, a, s)/np.sqrt(2*k*V)
    return rho, w[i]*h, 1/(2*F[i]), Tm
for V in (.18, .15, .1, .05):
    for hh in (.05, .2, 1., 3.):
        rho, wh, Tc, Tm = push(V, hh); print(f"   V={V} h={hh}: rho={rho:.4f} best omega*h={wh:.3f} pushing pays above T_c={Tc:.3f}; market capacity {Tm:.3f}; T_c/T={Tc/Tm:.3f}")
f = lambda z, rho: (1+rho*(1-np.exp(-z)))**2/z
print("   several equilibria, a=0, Sigma h=1, rho=10, 2k=45: roots V =", [round(1/brentq(lambda z: f(z, 10)-45, *b), 4) for b in ((.01, .1), (.1, 1), (1, 9))])
# time-domain simulation of the push, deterministic response, as a check of the Fourier formula
V, hh = .1, .2; rho, wh, Tc, Tm = push(V, hh); g = np.sqrt(1-V); de = .5+1/V-1; w = wh/hh; dt = 2e-4; t = np.arange(0, 400, dt); u = np.cos(w*t)
D = np.zeros(len(t));
E1 = np.exp(-de*dt); from scipy.signal import lfilter; D = lfilter([g*dt*np.sqrt(E1)/2]*2, [1, -E1], u)
m = int(round(hh/dt)); gain = (u[:-m]*(-D[:-m]+rho*(np.exp(.5*hh)*D[m:]-D[:-m]))).mean()/(u**2).mean()
print(f"   push simulated: gain per u^2 {gain:.5f}, formula {1/(2*Tc):.5f}")

print("6. PAYERS WHO REACT, V0=.09 a=.5 Sigma=.09 k=.01 s0=1 l0=.25")
S, a, k = .09, .5, .01
print(f"   price only: V=.02 loss per unit {np.sqrt(S-4*a*k):.4f}; exit at .40: V_min={2*k*S/(.16+4*a*k):.5f}, 1+rho={np.sqrt(.02/(2*k*S/(.16+4*a*k))):.4f}")
for F0, eta in ((.05, 2.), (.10, 2.), (.05, 1.5)):
    K = F0/.25**eta; lo = (1/(eta*K))**(1/(eta-1)); Psi = lo*(1-1/eta)
    gr = np.linspace(1e-4, 20, 400001); print(f"   F0={F0} eta={eta}: l={lo:.4f} s={(lo/.25)**-eta:.4f} Psi={Psi:.4f} (grid {np.max(gr-K*gr**eta):.4f}) V_min={2*k*S/(Psi**2+4*a*k):.5f}")
K = .8; d = np.sqrt(1-4*K*np.sqrt(.07)); print("   F0=.05 eta=2, price only: loss per unit", (1-d)/(2*K), (1+d)/(2*K))

print("7. COUNTEREXAMPLES, Sigma=1 a=.5 s=1 k=.1 V=.1")
S, a, s, k, V = 1., .5, 1., .1, .1; Rv = (S/V-2*a)/2
print("   c, L*, gap", c(V, S, a, s), Lst(V, S, a, s, k), Lst(V, S, a, s, k)-c(V, S, a, s))
print("   noise .5/2 half the time: ", 2*np.sqrt(k*Rv)*.5, "with mean size 1.25", 2*np.sqrt(k*Rv)*1.25)
print("   lot k=.4 V=.8:", .4*Lst(.5, S, a, s, .4), "no lot", Lst(.8, S, a, s, .4))
W = c(.1, S, a, s)*(1-np.sqrt(.6/.1)); print("   foolish price k=.3: capacity", -.9*W/.1/(.5-.3), "mean error", .9*.1+.1)
print("   one corrector with top-up: V=", (.1)**(1/3), "best by search", minimize_scalar(lambda V: -np.sqrt(1-V)*(1-np.sqrt(.1/V)), bounds=(.1, 1), method="bounded").x)
