"""Floating-point checks of the section 'One law'. Not a certificate. Seeds fixed."""
import os, sys
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1"); os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
rng = np.random.default_rng(20261224)
bad = 0
parts = sys.argv[1] if len(sys.argv) > 1 else "ABC"   # A, B: chain; C: everything else
def check(name, ok, info=""):
    global bad
    bad += (not ok)
    print(("ok   " if ok else "FAIL ") + name + ("  " + info if info else ""))
w = lambda K, a, S: S/(a+np.sqrt(a*a+K*S))

# 1. the chain for nonlinear strategies: grid filter for an OU value, R independent paths at once
def filt(phi, a=.25, S=1., sz=1., H=60., dt=.004, n=161, L=6., R=48, burn=15.):
    g = np.linspace(-L, L, n)
    P = np.exp(-(g[None, :]-np.exp(-a*dt)*g[:, None])**2/(2*S*dt)); P /= P.sum(1, keepdims=True)
    pi = np.tile(np.exp(-g**2/2), (R, 1)); pi /= pi.sum(1, keepdims=True); mu = rng.standard_normal(R)
    N, B = int(H/dt), int(burn/dt); acc = np.zeros((4, R))
    for i in range(N):
        p = pi@g; e = g[None, :]-p[:, None]; f = phi(e)
        if i >= B:         # conditional moments: less noise than sampling mu
            ce = (pi*f*e).sum(1); acc += np.array([(pi*e*e).sum(1), ce, (pi*f*f).sum(1), ce*ce])
        dQ = phi(mu-p)*dt+sz*np.sqrt(dt)*rng.standard_normal(R)
        pi = (pi*np.exp((f*dQ[:, None]-.5*f*f*dt)/sz**2))@P; pi /= pi.sum(1, keepdims=True)
        mu = np.exp(-a*dt)*mu+np.sqrt(S*dt)*rng.standard_normal(R)
    V, m, X, c2 = acc.mean(1)/(N-B)
    return V, m, X, c2, sz**2*(S-2*a*V)
RULES = [("linear 1.0 e", lambda e: e), ("1.2 sign(e)", lambda e: 1.2*np.sign(e)),
         ("2 tanh(3e)", lambda e: 2*np.tanh(3*e)), ("dead band 3(|e|-0.7)+", lambda e: 3*np.sign(e)*np.maximum(abs(e)-.7, 0)),
         ("clipped cube", lambda e: np.clip(e**3, -4, 4)), ("push-pull e-0.8sin(4e)", lambda e: e-.8*np.sin(4*e))]
if parts != "C":
    print("1. chain m^2 <= c(V)^2 <= V X, a=1/4, Sigma=sigma=1 (grid filter, 48 paths, tolerance 3%)")
    for name, phi in {"A": RULES[:3], "B": RULES[3:]}.get(parts, RULES):
        V, m, X, c2, c = filt(phi)
        check(f"{name:24s}", m*m <= c*1.03 and c <= V*X*1.03, f"V={V:.4f} m^2={m*m:.4f} E c_t^2={c2:.4f} c(V)^2={c:.4f} VX={V*X:.4f}")
if parts in "AB": print("failures:", bad); sys.exit(bad > 0)

print("2. frontier algebra, Laws I, II, IV")
r = 0; viol = 0
for _ in range(20000):
    a, S, sz, T, rho = rng.uniform(.01, 2), rng.uniform(.1, 3), rng.uniform(.2, 2), 10**rng.uniform(-1.5, 1.5), rng.uniform(0, 1)
    V = rng.uniform(0, 1)*w(rho, a, S); c = sz*np.sqrt(S-2*a*V-rho*V*V)
    gam = c-c*c/(2*T*V); r = max(r, abs(gam-(T*V/2-(c-T*V)**2/(2*T*V)))/(1+abs(gam)+T*V+c*c/(T*V)))
    if gam > 0:
        D = gam*rng.uniform(0, 1); b = 2*D/(T*V)
        viol += not (b <= 1+1e-12 and abs(c-T*V) <= np.sqrt(T*V*(T*V-2*D))*(1+1e-9)+1e-12)
        viol += not V >= w(rho+(1+np.sqrt(1-b))**2*T*T/sz**2, a, S)*(1-1e-9)
check("identity and inequality (20000 points)", r < 1e-12 and viol == 0, f"max residual {r:.1e}, violations {viol}")
a, S, k, T, V = .5, 2., .1, .4, 1.
c = np.sqrt(S-2*a*V); check("earlier counterexample to the relaxed set is excluded", c-c*c/(2*T*V)-k*T < .1, f"surplus {c-c*c/(2*T*V)-k*T:.2f} < 0.10")
a, S, k = .25, 1., .1; V0 = S/(2*a); Vg = np.linspace(2*k, V0, 2000001)[1:-1]
Ph = np.sqrt(S-2*a*Vg)*(1-np.sqrt(2*k/Vg)); i = Ph.argmax()
check("peak cubic V1^3 = 2k V0^2", abs(Vg[i]-(2*k*V0**2)**(1/3)) < 1e-4, f"V1={Vg[i]:.5f}, F_c={Ph[i]:.6f}")

print("3. path programme: the single trader is the maximiser")
# finite T, Sigma>0, deadline nu, start at the stationary point; perturb the path
a, S, nu, T, sz = .25, 1., .5, 2., 1.
f = lambda b: b**3*w(b*b/sz**2, a, S)/(sz**2*T*(nu+2*a))-1+b/T
b = brentq(f, 1e-9, T); V = w(b*b/sz**2, a, S); lam = b*V/sz**2; om = b*b/(T*(nu+2*a))
check("stationary costate", abs(lam*om-1+b/T) < 1e-10, f"beta={b:.5f} V={V:.5f}")
J0 = b*V*(1-b/(2*T))/nu; M = 400; dt = .002; col = lambda lo, hi: rng.uniform(lo, hi, M)
A, fr, ph, dc, sh = col(0, .9), 10**col(-1, 1), col(0, 6.3), col(0, 1), col(-.6, .6); A[0] = sh[0] = 0   # path 0 is the equilibrium itself, same discretisation
v = np.full(M, V); J = np.zeros(M)
for j in range(20000):               # horizon 40, all paths at once
    s_ = j*dt; m = b*v*(1+(A*np.sin(fr*s_+ph)+sh)*np.exp(-dc*s_)); J += np.exp(-nu*s_)*(m-m*m/(2*T*v))*dt; v = v+dt*(S-2*a*v-(m/sz)**2)
best = (J[1:]-J[0]).max(); err = abs(J[0]-J0)
check("no perturbed path earns more (400 paths)", best < 1e-5 and err < 1e-3, f"best difference {best:.2e}, value {J0:.5f}, discretisation error {err:.1e}")
k = b*b*V/(2*T*T); check("2k(Sigma+nu V)^2=(nu+2a)^2V^3 at the optimal T", abs(2*k*(S+nu*V)**2/((nu+2*a)**2*V**3)-1) < 1e-10)

print("4. lot")
for q in (.99, .9, .5, .1):
    rr = brentq(lambda r: 2*r-1-q*r**1.5, .5, 1); W = np.sqrt(rr*(1-rr))/(1-q*np.sqrt(rr))
    y = np.linspace(0, 1, 1000001); mx = (np.sqrt(y*(1-y))+q*W*np.sqrt(y)).max()
    GD = q/np.sqrt(1-q*q); check(f"q={q}: Bellman bound, below Lemma M", abs(mx-W) < 1e-9 and q*W < GD, f"pi_1={q*W:.6f} Lemma M={GD:.6f}")
# exact integrals for u = sum c_i exp(-g_i t), nu = 1; 30 digits, because the bound is infinitely steep at z = 1
from mpmath import mp, mpf, sqrt, nstr
mp.dps = 30; worst, tight = mpf(-9), mpf(0)
for _ in range(20000):
    n = rng.integers(1, 4); g = [mpf(float(x)) for x in rng.uniform(.05, 6, n)]; c = [mpf(float(x)) for x in rng.uniform(-.3, 1, n)]
    if rng.random() < .5: g = [mpf(1)]+g; c = [mpf(1)]+[x*mpf(10)**(-int(rng.integers(0, 8))) for x in c]
    pr = [(x*y, gx+gy) for x, gx in zip(c, g) for y, gy in zip(c, g)]
    N = sum(x/y for x, y in pr); E = sum(x/(1+y) for x, y in pr)/N; z = abs(sqrt(2)*sum(x/(1+y) for x, y in zip(c, g))/sqrt(N))
    if z < 1/sqrt(2): continue
    d = abs(1-E-mpf(1)/3); q = max(mpf(0), 1-z*z); B = sqrt(2)/3*z*sqrt(q)+mpf(2)/3*q
    worst = max(worst, d-B); tight = max(tight, d/B) if B > 1e-12 else tight
check("one-third bound (20000 schedules, exact integrals)", worst < mpf(10)**-14, f"largest d - bound {nstr(worst, 3)}, largest ratio {nstr(tight, 5)}")

print("5. two-state value: right half and Law II fail (exact stationary filter density)")
a, S, sz = .5, 1., 1.
for T in (2, 10, 100, 1000):
    g = a*sz**2/T**2             # stationary density (1-m^2)^-2 exp(-g/(1-m^2)); m=tanh y
    I = lambda n: quad(lambda y: np.cosh(y)**(2-n)*np.exp(-g*np.cosh(y)**2), 0, 30, limit=500, points=[1, 5, 10])[0]
    V = I(2)/I(0); X = T*T*V; L = sz**2*(S-2*a*V)
    print(f"     T={T:5d} V={V:.3e} V/w={V/w(T*T/sz**2, a, S):.3f} VX={V*X:.3e} c(V)^2={L:.4f} m^2={(T*V)**2:.3e}")
check("right half fails, left half holds at T=1000", V*X < L and (T*V)**2 <= L)
print("failures:", bad)
sys.exit(bad > 0)
