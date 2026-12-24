"""Floating-point checks for the module sec_prices_quantities.tex. No randomness.
A: kill test K(T)=T^2, Gaussian harvest plus burst cycle, exact Riccati by quadrature.
B: dump cost bound of the reset lemma for a very steep rent K(T)=exp(T^2)-1.
C: ceiling bound on constant Gaussian linear profiles with K(T)=eta T^2/(1-T), Tbar=1."""
import numpy as np
if not __debug__:
    raise SystemExit("run without -O: some tests are assert statements")
from scipy.integrate import quad
from scipy.special import gamma
from scipy.optimize import brentq, minimize_scalar

Sig, sz, a = 1.0, 1.0, 0.25
C43 = 3*4**(-2/3)                          # psi(x)=C43|x|^(4/3) for K=T^2
m43 = 2**(2/3)*gamma(7/6)/np.sqrt(np.pi)    # E|Z|^(4/3)

print("A0 psi closed form against numerical minimisation")
for x in (0.01, 1.0, 37.0):
    r = minimize_scalar(lambda s: x*x/(2*np.exp(s))+np.exp(2*s), bounds=(-12,8), method="bounded",
                        options={"xatol":1e-12})
    print(f"  x={x:g} numeric={r.fun:.10g} closed={C43*x**(4/3):.10g}")
    assert abs(r.fun/(C43*x**(4/3))-1) < 1e-8

def dump(beta, v0, v1):
    """constant slope beta from variance v0 down to v1: (duration, revenue, cost)"""
    f = lambda v: beta**2*v**2/sz**2 - (Sig-2*a*v)        # -dv/dt
    g = lambda s, h: h(np.exp(s))*np.exp(s)/f(np.exp(s))
    q = lambda h: quad(g, np.log(v1), np.log(v0), args=(h,), limit=500, epsrel=1e-11)[0]
    return (q(lambda v: 1.0), q(lambda v: beta*v),
            q(lambda v: C43*m43*(beta**2*v)**(2/3)))

# harvest at constant variance vh
vh = 1.0
c = sz*np.sqrt(Sig-2*a*vh)
rate = c - C43*m43*(c/np.sqrt(vh))**(4/3)
print(f"A1 harvest vh={vh} surplus rate={rate:.6f} (positive)")

print("A2 cycle: harvest 1, dump to eps^2, n silent/dump pairs, silent ramp to vh; beta=eps^-9")
print("    eps          V        surplus    V/eps    one-burst cost  revenue")
for eps in (0.2, 0.1, 0.05, 0.02, 0.01, 0.005):
    b = eps**-9
    e2 = eps**2
    th = 1.0
    t1, r1, k1 = dump(b, vh, e2)
    n = int(np.ceil(Sig/eps**3))
    ts = np.log((Sig-2*a*e2)/(Sig-4*a*e2))/(2*a)          # silent e2 -> 2 e2
    t2, r2, k2 = dump(b, 2*e2, e2)
    ramp = np.log((Sig/(2*a)-e2)/(Sig/(2*a)-vh))/(2*a)
    P = th+t1+n*(ts+t2)+ramp
    V0 = Sig/(2*a)
    int_ramp = V0*ramp - (V0-e2)*(1-np.exp(-2*a*ramp))/(2*a)
    int_sil = V0*ts - (V0-e2)*(1-np.exp(-2*a*ts))/(2*a)
    V_up = (vh*th + vh*t1 + n*(int_sil+2*e2*t2) + int_ramp)/P   # upper bound in the dumps
    Pi = (rate*th + r1 - k1 + n*(r2-k2))/P
    print(f"  {eps:7.3f}  {V_up:.6e}  {Pi:.6e}  {V_up/eps:.4f}  {k1:.3e}  {r1:.3e}")
    assert Pi > 0

print("B reset cost bound  sz^2 ln(M/eps^2)/T + 2 sz^2 K(T)/(beta^2 eps^2), K=exp(T^2)-1")
eps, M = 1e-2, 1+2*Sig
for T in (2., 4., 8., 16., 24.):
    # log10 of beta chosen so that the rent term equals the first term
    first = sz**2*np.log(M/eps**2)/T
    logK = T*T                                             # ln K(T) up to O(e^-T^2)
    lnb = 0.5*(np.log(2*sz**2/eps**2)+logK-np.log(first))
    print(f"  T={T:4g}  cost bound={2*first:.4f}  log10 beta={lnb/np.log(10):.1f}")

print("C ceiling: all solvent constant linear profiles obey 2a sz^2 V + 4 V^2 >= sz^2 Sig")
def psi_hard(x):                      # K(T)=eta*T^2/(1-T) on [0,1)
    return minimize_scalar(lambda T: x*x/(2*T)+eta*T*T/(1-T), bounds=(1e-12,1-1e-12),
                           method="bounded", options={"xatol":1e-13}).fun
z, w = np.polynomial.hermite_e.hermegauss(120); w = w/w.sum()
root = brentq(lambda V: 2*a*sz**2*V+4*V**2-sz**2*Sig, 1e-9, 2)
for eta in (1.0, 0.1, 0.01, 1e-4):
    low = np.inf
    for V in np.linspace(0.02, 1.99, 400):
        beta = sz*np.sqrt(Sig-2*a*V)/V     # stationary slope at variance V
        surplus = beta*V - sum(wi*psi_hard(beta*np.sqrt(V)*abs(zi)) for zi, wi in zip(z, w))
        if surplus >= 0:
            low = min(low, V)
    print(f"  eta={eta:g}: least solvent V on the grid {low:.4f}  >=  bound {root:.4f}")
    assert low >= root
