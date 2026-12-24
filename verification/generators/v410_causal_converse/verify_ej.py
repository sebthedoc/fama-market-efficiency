"""Floating-point checks for the module on news that jumps (labels ej:). Not certified; the proofs do not use this file.
Units: sigma_z = 1, values +1 and -1, switching rate a/2 in each direction."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, linprog
nbad = 0
def chk(name, ok):
    global nbad
    nbad += (not ok); print("   ok  " if ok else "   FAIL", name)
F = lambda u: np.sqrt(u)*np.arctanh(np.sqrt(u)) if u > 0 else 0.
a = .5
print("1. rules x = M(1-p^2/s^2)(mu-p): stationary error V, effort X, bound 2aF(1-V)")
def rule(s, M, n=400001):
    # u = s - |p| on a log grid; density f ~ c^-2 exp(-int 2 a y/c^2), c = (1-y^2) M (1-y^2/s^2)
    u = np.geomspace(1e-14, s, n); y = s - u
    c = (1 - y*y)*M*(2*s*u - u*u)/s**2; g = 2*a*y/c**2          # d ln(c^2 f)/dy = -g
    G = -np.concatenate([np.cumsum(((g[1:] + g[:-1])/2*np.diff(u))[::-1])[::-1], [0]])   # -int from u to s, summed from the safe end
    w = np.exp(G)/c**2
    I = lambda h: np.sum((w*h)[1:] * np.diff(u)/2 + (w*h)[:-1]*np.diff(u)/2)
    N = I(np.ones(n)); T = M*(2*s*u - u*u)/s**2
    return I(1 - y*y)/N, I(T*T*(1 - y*y))/N, I(T*(1 - y*y))/N, 2*a*I(y*np.arctanh(y))/N
for s in (.5, .9, .99):
    for M in (3., 30., 300., 3000., 30000.):
        V, X, m, id_ = rule(s, M)
        print("   s=%.2f M=%-5g V=%.6f X=%.6f identity %.6f bound %.6f X/bound=%.5f revenue %.4f" % (s, M, V, X, id_, 2*a*F(1-V), X/(2*a*F(1-V)), m))
        chk("effort above the bound, identity", X >= 2*a*F(1-V)*(1 - 1e-6) and abs(X - id_) < 1e-5)
print("2. linear rule x = T(mu-p) against the bound as V -> 0")
def lin(T):
    e = a/T**2; z = lambda h: quad(lambda t: np.exp(-e*(np.cosh(t)**2 - 1))*np.cosh(t)**2*h(t), 0, np.arcsinh(np.sqrt(40/e)) + 1, limit=400)[0]
    return z(lambda t: 1/np.cosh(t)**2)/z(lambda t: 1.)
for T in (1., 10., 1e3, 1e5):
    V = lin(T); b = a*(2*np.arctanh(np.sqrt(1-V)))*np.sqrt(1-V) if V > 1e-12 else a*np.log(4/V)
    print("   T=%-7g V=%.4e X=%.4f bound %.4f ratio %.4f" % (T, V, T*T*V, b, T*T*V/b))
    chk("linear rule above the bound", T*T*V >= b)
print("3. Law II floor: root of 2aF(1-V) = Q V, against the linear rule with T^2 = Q and the Gaussian floor")
for Q in (1., 4., 100., 1e4):
    r = brentq(lambda V: 2*a*F(1-V) - Q*V, 1e-14, 1 - 1e-14); S = 2*a
    print("   Q=%-6g floor %.6f  linear rule %.6f  Gaussian news, same variance rate %.6f" % (Q, r, lin(np.sqrt(Q)), S/(a + np.sqrt(a*a + Q*S))))
    chk("floor <= linear rule", r <= lin(np.sqrt(Q)))
print("4. Monte Carlo of the closed loop, s=0.9, M=3")
rng = np.random.default_rng(7); n, dt, H = 4000, 5e-4, 12.; s, M = .9, 3.
S = rng.choice([-1., 1.], n); p = np.zeros(n); A = np.zeros(3); k0 = int(4/dt)
for k in range(int(H/dt)):
    T = M*(1 - p*p/s**2); x = T*(S - p); dQ = x*dt + np.sqrt(dt)*rng.normal(size=n)
    if k >= k0: A += [np.mean((S - p)**2), np.mean(x*x), 1]
    p = np.clip(p - a*p*dt + (1 - p*p)*T*dQ, -s, s); S = np.where(rng.random(n) < a/2*dt, -S, S)
V, X, *_ = rule(s, M); print("   simulated V %.4f X %.4f; quadrature V %.4f X %.4f" % (A[0]/A[2], A[1]/A[2], V, X))
chk("simulation within 1 per cent", abs(A[0]/A[2]/V - 1) < .01 and abs(A[1]/A[2]/X - 1) < .01)
print("5. two states, asymmetric rates: linear programme over belief laws, checked against the symmetric closed form")
def lpR(l01, l10, V, n=401):
    q = (np.arange(n) + .5)/n; L = (1-q)*l01 - q*l10            # drift of q = P(state 1)
    N = L*np.log((1-q)/q); st = l01/(l01 + l10)
    r = linprog(N, A_ub=[4*q*(1-q)], b_ub=[V], A_eq=[np.ones(n), q], b_eq=[1, st], bounds=(0, None)); return r.fun, q[r.x > 1e-9]
for V in (.6, .2, .05): print("   symmetric V=%.2f LP %.5f closed form %.5f" % (V, lpR(a/2, a/2, V)[0], a*F(1-V)))
chk("LP against closed form", all(abs(lpR(a/2, a/2, V)[0]/(a*F(1-V)) - 1) < 2e-3 for V in (.6, .2, .05)))
for V in (.3, .1): v, sup = lpR(.1, .4, V); print("   rates 0.1, 0.4, V=%.2f: R=%.5f, belief support %s" % (V, v, np.round(sup, 3)))
print("6. one-bit secret: total effort cannot exceed 2 ln 2 = %.6f" % (2*np.log(2)))
def total(t, T=1.):   # rule x = T(mu-p), no switching; Gauss-Hermite in the log-likelihood
    z, w = np.polynomial.hermite_e.hermegauss(80); w = w/w.sum(); s = np.linspace(0, t, 4001)
    v = np.array([(w*(1 - np.tanh(T*T*r + T*np.sqrt(r)*z))).sum() for r in s]); X = T*T*np.sum((v[1:] + v[:-1])/2*np.diff(s))
    l = T*T*t + T*np.sqrt(t)*z; q = 1/(1 + np.exp(-2*l)); ell = -np.log(q)      # log loss of the true state
    return X, 2*(np.log(2) - (w*ell).sum())
for t in (.5, 2., 12.): print("   t=%g: effort %.5f, twice the information %.5f" % ((t,) + total(t)))

chk("effort equals twice the information", all(abs(total(t)[0] - total(t)[1]) < 1e-4 for t in (.5, 2., 12.)))
print("failures", nbad)
raise SystemExit(1 if nbad else 0)
