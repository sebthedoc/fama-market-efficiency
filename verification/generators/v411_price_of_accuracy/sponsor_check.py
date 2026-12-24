# Payment -eta(mu-p)^2, quadratic cost T. Linear stationary equilibria incl. mirror ones (beta<0). floating point
import numpy as np
from scipy.optimize import brentq
rng=np.random.default_rng(4)
def setup(a,S,s,T):
    V0=S/2/a;c=lambda v:s*np.sqrt(S-2*a*v)
    good=lambda v:s*s*S/(2*T*v*v)-a*s*s/c(v);mir=lambda v:s*s*S/(2*T*v*v)+a*s*s/c(v)
    return V0,c,good,mir
def riccati(a,T,eta,lam):   # value 1/2 w e^2 from zero horizon, time to go
    w=0.;t=0
    while t<4000/a:
        f=-2*a*w-2*eta+T*(1-lam*w)**2;h=.02/(2*a+2*T*abs(lam)*(1+abs(lam*w)));w+=h*f;t+=h
        if abs(w)>1e9: return np.inf
        if abs(f)<1e-12*(1+abs(eta)): break
    return w
def case(a,S,s,T,eta,verb=True):
    V0,c,good,mir=setup(a,S,s,T);g=np.linspace(1e-4,1-1e-7,200001)*V0;out=[]
    for nm,f,sg in(('straight',good,1),('mirror',mir,-1)):
        d=f(g)-eta
        for i in np.where(d[:-1]*d[1:]<0)[0]:
            V=brentq(lambda v:f(v)-eta,g[i],g[i+1],xtol=1e-15);be=sg*c(V)/V;lam=sg*c(V)/s**2;w=riccati(a,T,eta,lam)
            pay=sg*c(V)-c(V)**2/(2*T*V)-eta*V
            out.append((nm,V/V0,be,T*(1-lam*w),pay,w/2*(S+lam**2*s*s)))
    if verb:
        print(f'a={a} Sigma={S} sigma={s} T={T} eta={eta}  (T/2={T/2}, V0={V0})')
        for o in out: print('   %-9s V/V0 %.5f beta %.6f  best reply from Riccati %.6f  payoff %.6f  value %.6f'%o)
    return out
case(1,1,1,1,7.0);case(1,1,1,1,40.);case(1,1,1,1,4.);case(1,1,1,1,-1.)
bad=0;n=0
for _ in range(60):
    a,S,s,T=np.exp(rng.normal(0,.4,4));V0,c,good,mir=setup(a,S,s,T);eta=max(T/2,mir(V0*np.linspace(.01,.99,500)).min())*(1.05+2*rng.random())
    for o in case(a,S,s,T,eta,False): n+=1;bad=max(bad,abs(o[2]-o[3])/abs(o[2]),abs(o[4]-o[5])/abs(o[4]))
print('random cases',n,'worst relative mismatch of best reply and value',bad)
# execution subsidy: T'=Sigma c/(2aV^2) puts the peak of W_T' at V; bill with lump-sum fee = W_T(peak)-W_T(V)
e=0
for _ in range(200):
    a,S,s,T=np.exp(rng.normal(0,.4,4));V0,c,good,mir=setup(a,S,s,T);V=V0*rng.uniform(.03,.97);T1=s*s*0+S*c(V)/(2*a*V*V)
    WT=lambda v,t:c(v)-c(v)**2/(2*t*v);v=np.linspace(1e-3,1-1e-6,200001)*V0;e=max(e,abs(v[np.argmax(WT(v,T1))]/V-1))
print('peak of W_T1 against V, worst relative (grid 5e-6 V0):',e)
# nonlinear deviations against the mirror price (eta=7, larger-error root): simulated payoff
a=S=s=T=1.;eta=7.;o=[q for q in case(1,1,1,1,7.,False) if q[0]=='mirror'][-1];V=o[1]*.5;lam=-np.sqrt(1-2*V);be=o[2]
N,dt,nst=20000,.004,5000
def sim(rule,seed=1):
    r=np.random.default_rng(seed);e=r.normal(0,np.sqrt(V),N);tot=0.
    for i in range(nst):
        x=rule(e);tot+=np.mean(x*e-x*x/2-eta*e*e);e=e+(-e-lam*x)*dt+np.sqrt(dt)*(r.normal(size=N)-lam*r.normal(size=N))
    return tot/nst
b0=sim(lambda e:be*e);print('mirror root V/V0 %.4f: own rule'%o[1],round(b0,5),'theory',round(o[4],5))
for nm,f in(('silence',lambda e:0*e),('beta*1.3',lambda e:1.3*be*e),('beta*0.7',lambda e:.7*be*e),('price taker T e',lambda e:e),('-T e',lambda e:-e),('sign',lambda e:-.5*np.sign(e)),('cubic',lambda e:be*e-.3*e**3),('threshold',lambda e:be*e*(abs(e)>.5)),('tanh',lambda e:-np.tanh(2*e))):
    print('   ',nm,round(sim(f)-b0,5))
