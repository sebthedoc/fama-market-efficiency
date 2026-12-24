"""Checks for Section N15. Independent of the proof where possible.
A: root of the scalar equation, uniqueness by scan. B: best response from a Riccati ODE / policy search with rivals fixed.
C: all sign changes over general linear profiles (random starts). D: simulation of error and pay, and of deviations.
E: stated bounds and comparative statics on random markets."""
import numpy as np
from scipy.optimize import brentq, fsolve, minimize_scalar
from scipy.integrate import solve_ivp
rng=np.random.default_rng(1)
def resp(T,A): return T*A*2/(T+A+np.sqrt(T*T+A*A))      # T+A-sqrt(T^2+A^2), stable form
def solve(T,a,S,s,r=0.):
    T=np.asarray(T,float); al=a+r/2; V0=S/(2*a) if a>0 else np.inf
    c=lambda V:s*np.sqrt(max(S-2*a*V,0))
    def G(V): 
        A=c(V)/V+(al*s*s/c(V) if al>0 else 0); return (resp(T,A).sum()*V/c(V)-1)
    hi=V0*(1-1e-13) if a>0 else 1e9
    V=brentq(G,1e-12*S,hi,xtol=1e-15,rtol=1e-14); B=c(V)/V; A=B+(al*s*s/c(V) if al>0 else 0)
    be=resp(T,A); b=be/T
    return dict(V=V,B=B,A=A,beta=be,b=b,lam=c(V)/s**2,c=c(V),pay=be*V*(1-b/2),h=(1-b)*s*s/c(V),G=G)
W=lambda V,T,a,S,s:s*np.sqrt(S-2*a*V)-s*s*(S-2*a*V)/(2*T*V)
def W1(T,a,S,s):
    V0=S/(2*a); o=minimize_scalar(lambda V:-W(V,T,a,S,s),bounds=(1e-9*V0,V0*(1-1e-12)),method='bounded',options=dict(xatol=1e-13)); return o.x,-o.fun
bad=[]
def ck(n,ok,info=''): print(('ok   ' if ok else 'FAIL ')+n,info); (None if ok else bad.append(n))
# A/E random markets
m={k:0. for k in 'uni pay symm ricc ratio stat maj herf law1'.split()}; minratio=9
for _ in range(400):
    N=rng.integers(1,7); T=np.exp(rng.normal(0,1.5,N)); a,S,s=np.exp(rng.normal(0,.7,3)); r=rng.choice([0,rng.exponential()])
    e=solve(T,a,S,s,r); al=a+r/2; V0=S/2/a
    g=np.array([e['G'](v) for v in V0*np.linspace(1e-6,1-1e-9,400)]); m['uni']=max(m['uni'],abs((np.diff(np.sign(g))!=0).sum()-1))
    # Riccati ODE for trader 0, rivals fixed
    k=al+e['lam']*(e['B']-e['beta'][0]); l=e['lam']; T0=T[0]
    f=lambda t,h:T0*(1-l*h)**2/2-k*h
    h=solve_ivp(lambda t,h:f(t,h),(0,60/np.sqrt(k*k+2*k*l*T0)),[0.],method='LSODA',rtol=1e-10,atol=1e-13).y[0,-1]*1.
    m['ricc']=max(m['ricc'],abs(h/e['h'][0]-1)); m['pay']=max(m['pay'],abs(e['pay'][0]/(e['A']*e['V']*(1-e['b'][0]))-1) if r==0 else 0)
    if r==0:
        g0=h*(S+l*l*s*s)/2; m['pay']=max(m['pay'],abs(g0/e['pay'][0]-1))
        Tt=T.sum(); v1,w1=W1(Tt,a,S,s); 
        q=np.full(N,Tt/N); es=solve(q,a,S,s); v=es['V']/V0
        m['symm']=max(m['symm'],abs(es['b'][0]-(2*(N-1)-(N-2)*v)/((2*N-1)-(N-1)*v)),abs(es['pay'].sum()-W(es['V'],Tt,a,S,s))/w1)
        ra=es['pay'].sum()/w1; minratio=min(minratio,ra-N/(2*N-1)); m['maj']=max(m['maj'],(es['V']-e['V'])/V0)
        Vi=brentq(lambda V:s*np.sqrt(max(S-2*a*V,0))-Tt*V,0,V0); m['law1']=max(m['law1'],(Vi-e['V'])/V0)
    m['herf']=max(m['herf'],(T.sum()-e['B'])-(T**2).sum()/(2*e['A']))
    e2=solve(np.append(T,.3),a,S,s,r); m['stat']=max(m['stat'],(e2['V']-e['V'])/V0)
    if N>1: e3=solve(np.append(T[2:],T[0]+T[1]),a,S,s,r); m['stat']=max(m['stat'],(e['V']-e3['V'])/V0)
for k in m: ck('random markets: '+k, m[k]<1e-6, f'{m[k]:.2e}')
ck('pay ratio > N/(2N-1)',minratio>-1e-9,f'smallest excess {minratio:.2e}')
# C all linear profiles: solve the first-order system from random starts
def sysF(be,T,a,S,s):
    B=be.sum(); 
    # V from 2aV+B^2V^2/s^2=S
    q=B*B/s**2; V=(-a+np.sqrt(a*a+q*S))/q if q>1e-14 else S/2/a
    l=B*V/s**2; h=(1-be/T); return h*(a+l*(B-be))-l*be**2/(2*T)
found=set(); T=np.array([1.,2.,.5]); mp=0
for _ in range(1500):
    x,_,ier,_=fsolve(sysF,rng.normal(0,5,3),args=(T,.5,1.,1.),full_output=1)
    if ier==1 and abs(sysF(x,T,.5,1.,1.)).max()<1e-9 and abs(x.sum())>1e-5: found.add(tuple(np.round(x,5)+0.))
ok=[x for x in found if all(0<=xi/t<=2 for xi,t in zip(x,T))]; e=solve(T,.5,1.,1.)
ck('only one first-order solution in which nobody loses',len(ok)==1 and np.allclose(ok[0],e['beta'],atol=1e-4),f'{len(found)} solutions in all, equilibrium {np.round(e["beta"],5)}')
# D simulation: exact in rate form, discrete step; common shocks for deviations
T=np.array([2.,2.,1.]); a,S,s=.5,1.,1.; e=solve(T,a,S,s); dt=.002; M=4000; n=int(60/dt)
def sim(dev,seed=5):
    g=np.random.default_rng(seed); z=g.normal(0,np.sqrt(e['V']),M); I=np.zeros(M); p=0; v=0
    for k in range(n):
        x=dev(z,k*dt); riv=(e['B']-e['beta'][0])*z; p+=(x*z-x*x/2/T[0]).mean(); v+=(z*z).mean()
        z=z*(1-a*dt)-e['lam']*(x+riv)*dt+np.sqrt(dt)*(np.sqrt(S)*g.normal(size=M)-e['lam']*s*g.normal(size=M))
    return p/n,v/n
b0=e['beta'][0]; p0,v0=sim(lambda z,t:b0*z); ck('simulation: error, pay of trader 1',abs(v0/e['V']-1)<.02 and abs(p0/e['pay'][0]-1)<.02,f"{v0:.4f}/{e['V']:.4f}  {p0:.4f}/{e['pay'][0]:.4f}")
for nm,d in dict(half=lambda z,t:.5*b0*z,more=lambda z,t:1.5*b0*z,cap=lambda z,t:T[0]*z,cubic=lambda z,t:b0*z*(1+.3*np.tanh(z)**2),pulse=lambda z,t:b0*z*2*(int(t)%2),constant=lambda z,t:b0*z+.2).items():
    p,_=sim(d); ck('deviation '+nm+' pays less',p<p0,f'{p:.4f}<{p0:.4f}')
print('\nTable, Sigma=s=1, a=1/2 (V0=1,c0=1): capacity N error pay/joint-best commitment-error best-pay')
for Tt in (1,10,100):
    v1,w1=W1(Tt,.5,1.,1.)
    for N in (1,2,3,10):
        q=solve(np.full(N,Tt/N),.5,1.,1.); print(f"{Tt:4d} {N:3d} V={q['V']:.4f} b={q['b'][0]:.4f} total={q['pay'].sum():.4f} ratio={q['pay'].sum()/w1:.4f}   joint V={v1:.4f} W={w1:.4f}")
    Vi=brentq(lambda V:np.sqrt(1-V)-Tt*V,0,1); print(f"{Tt:4d} inf V={Vi:.4f} total={Tt*Vi/2:.4f} ratio={Tt*Vi/2/w1:.4f}")
print('RESULT:','all pass' if not bad else bad)
