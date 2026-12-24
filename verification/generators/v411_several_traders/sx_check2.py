"""sx:cor:many (both lines) and sx:cor:cheap with unequal capacities."""
import numpy as np
from scipy.optimize import brentq
rng=np.random.default_rng(2)
R=lambda T,A:2*T*A/(T+A+np.sqrt(T*T+A*A))
def V_(T,a,S,s):
    V0=S/2/a
    def G(V): c=s*np.sqrt(S-2*a*V); A=c/V+a*s*s/c; return R(T,A).sum()*V/c-1
    V=brentq(G,1e-13*V0,V0*(1-1e-12),xtol=1e-18,rtol=1e-14); c=s*np.sqrt(S-2*a*V); return V,c,c/V+a*s*s/c
w=[9,9,9]
for _ in range(3000):
    N=rng.integers(2,200); T=np.exp(rng.normal(0,rng.uniform(0,1.5),N)+rng.normal(0,2)); a,S,s=np.exp(rng.normal(0,.7,3))
    V,c,A=V_(T,a,S,s); Tt=T.sum(); H=(T**2).sum()/Tt**2; B=c/V
    q=s*s*2*a; Vt=2*s*s*S/(q+np.sqrt(q*q+4*Tt**2*s*s*S))
    w=[min(w[0],B/Tt-1+H/2/(1-H**.5)),min(w[1],V/Vt-1),min(w[2],Tt/B-V/Vt)]
print('cor many, smallest slacks (must be >= 0):',w,'pass' if min(w)>-1e-9 else 'FAIL')
t=np.array([1.,2.,.3]); A0=brentq(lambda A:R(t,A).sum()-A,.01,50); lim=1-R(t,A0)/t
for tau in (1e2,1e4,1e6):
    V,c,A=V_(tau*t,.5,1.,1.); print(tau,V,A*V*(1-R(tau*t,A)/(tau*t)))
pay=A*V*(1-R(tau*t,A)/(tau*t)); print('limit',lim,'pass' if abs(pay-lim).max()<1e-4 else 'FAIL')
