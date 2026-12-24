"""Checks for Section N2. (A) discrete-date market with the price set BEFORE the flow of the date: exact enumeration of
the exchange identity and of the quadratic bound. (B) one-period market with the price set AFTER the flow.
(C) two states, proportional charge: gap = saving by the forecast - shortfall of the hidden part."""
import numpy as np, io, contextlib, itertools
rng=np.random.default_rng(1)
# (A) two dates, mu in {-1,1} hidden state path (mu1,mu2), noise z in {-1,1}*; flow Q_n = x_n+z_n with x from a finite set
worst=0; low=9
from scipy.stats import norm
gz,wz=np.polynomial.hermite_e.hermegauss(60); wz=wz/wz.sum()
for trial in range(200):
    P=rng.dirichlet(np.ones(4)); st=[(-1.,-1.),(-1.,1.),(1.,-1.),(1.,1.)]
    a=rng.normal(size=4)*2; b=rng.normal(size=4); c=rng.normal(size=4)      # x1=a_s, x2=b_s+c_s*tanh(Q1)
    m1=P@np.array([s[0] for s in st]); x1h=P@a; y1=a-x1h
    rev=P@(a*np.array([s[0] for s in st]))-x1h*m1; sy=P@(y1*np.array([s[0] for s in st]))
    cost=P@a**2/2; cy=P@y1**2/2; fc=x1h**2/2
    # date 2: posterior after Q1 (Gaussian noise), integrate over s and z
    for i in range(4):
        q=a[i]+gz; L=np.array([P[j]*norm.pdf(q-a[j]) for j in range(4)]); L/=L.sum(0)
        x2=b[:,None]+c[:,None]*np.tanh(q); xh=(L*x2).sum(0); m2=(L*np.array([s[1] for s in st])[:,None]).sum(0)
        w=P[i]*wz; rev+=w@(x2[i]*(st[i][1]-m2)); sy+=w@((x2[i]-xh)*st[i][1])
        cost+=w@x2[i]**2/2; cy+=w@(x2[i]-xh)**2/2; fc+=w@xh**2/2
    worst=max(worst,abs(rev-sy),abs((sy-cy)-(rev-cost)-fc)); low=min(low,(sy-cy)-(rev-cost))
print('(A) largest error of the identity',worst,'; least surplus gain from hiding',low)
# (B)
for T in (.5,1.,4.,1e6):
    S=s2=1.; from scipy.optimize import brentq,minimize_scalar
    be=brentq(lambda b:(s2-b*b*S)/(b*b*S+s2)-b/T,0,1); f=lambda b:b*S*s2/(b*b*S+s2)-b*b*S/2/T
    r=minimize_scalar(lambda b:-f(b),bounds=(0,1.5),method='bounded',options={'xatol':1e-10}); print('(B) T',T,'equilibrium beta',round(be,5),'surplus',round(f(be),6),' best linear commitment beta',round(r.x,5),round(-r.fun,6))
# (C)
src=open('two_state_numbers.py').read()
src=src.replace("return r,ok,p1,pay,tr(w*2*GG*(P>p1))/tr(w)","n=tr(w); return r,ok,p1,pay,(k*tr(w*(2*GG-GG/P)*(P>p1))/n,(1-k)*(e0-tr(w*2*GG)/n))")
src=src.split("x0=[.6729")[0]
exec(src)
prev=None
for k,G in ((.5,.5295),(.2,.763),(.1,.84166),(.05,.88193),(.02,.90681),(.01,.91534)):
    for dl in np.linspace(1.4,2.6,13):
        try: r,ok,p1,pay,(sv,sh)=solve(k,[G,dl])
        except Exception: continue
        if ok==1 and .5<p1<1 and abs(r[0]-G)<2e-3: break
    F=(1-k)*e0
    print(f'(C) kappa {k} Gamma-F {r[0]-F:.6f} saving {sv:.6f} shortfall {sh:.6f} saving-shortfall {sv-sh:.6f}')
