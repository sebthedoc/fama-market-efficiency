"""Checks for Section N16. Units Sigma=s=1,a=1/2 (V0=1,c0=1), which is general by scaling."""
import sys, numpy as np
part=sys.argv[1] if len(sys.argv)>1 else 'all'   # run parts 1,2,3,4 at the same time
from scipy.optimize import brentq, minimize_scalar
rng=np.random.default_rng(3)
R=lambda T,A:2*T*A/(T+A+np.sqrt(T*T+A*A)); c=lambda V:np.sqrt(1-V)
def eq(T):
    T=np.asarray(T,float)
    def G(V): A=c(V)/V+.5/c(V); return R(T,A).sum()*V/c(V)-1
    V=brentq(G,1e-13,1-1e-13,xtol=1e-17,rtol=1e-14); A=c(V)/V+.5/c(V); return V,A,A*V*(1-R(T,A)/T)
def ck(n,ok,i=''): print('ok  ' if ok else 'FAIL',n,i)
bN=lambda v,N:(2*(N-1)-(N-2)*v)/((2*N-1)-(N-1)*v)
def VN(k,N): return brentq(lambda V:np.sqrt(2*k/V)-bN(V,N),2*k*(1+1e-13),1-1e-13,xtol=1e-16)
Wk=lambda V,k:c(V)*(1-np.sqrt(2*k/V))
if part in ('all','1'):
    # 1 own pay falls when a rival is added or grows (unequal capacities)
    w=-9
    for _ in range(3000):
        T=np.exp(rng.normal(0,2,rng.integers(1,6))); p=eq(T)[2]; q=eq(np.append(T,np.exp(rng.normal(0,2))))[2][:-1]; w=max(w,(q/p-1).max())
        if len(T)>1: U=T.copy(); U[-1]*=1.5; w=max(w,(eq(U)[2]/p-1)[:-1].max())
    ck('rivals lower own pay',w<0,w)
if part in ('all','2'):
    # 2 given capacity: count, bounds
    worst=[9,-9]
    for _ in range(1500):
        T=np.exp(rng.normal(1,2)); phi=np.exp(rng.uniform(np.log(2e-3),0))*eq([T])[2][0]; N=1
        while eq(np.full(N+1,T))[2][0]>=phi: N+=1
        V=eq(np.full(N,T))[0]; r=V*T/2/phi; worst[0]=min(worst[0],r)
        if N>1: up=(N+1)*(2*N-1)/(2*N*(N-1))/(1-1/(2*N+1)**2); worst[1]=max(worst[1],r/up)
    ck('fixed capacity: 1<=V/(2phi/T)<bound',worst[0]>=1 and worst[1]<1,worst)
if part in ('all','3'):
    # 3 rented: V_N root, bounds, uniqueness of capacity choice against price rule, over T by brute force
    m=0;bad=0
    for _ in range(1500):
        k=max(1e-6,.5*np.exp(-rng.exponential(3))); N=int(rng.integers(1,12)); V=VN(k,N); b=np.sqrt(2*k/V); T=c(V)/(N*V*b); lam=c(V)
        Ve,_,p=eq(np.full(N,T)); m=max(m,abs(Ve/V-1)); pay=c(V)*(1-b)/N; m=max(m,abs((p[0]-k*T)/pay-1)*pay)
        K=.5+lam*(N-1)*b*T; D=1+lam**2
        def P(t): # best pay at capacity t against fixed rule: Riccati root
            h=t/((t*lam+K)+np.sqrt(K*K+2*t*lam*K)); return h*D/2-k*t   # stable form of the smaller root
        g=T*np.exp(np.linspace(-8,8,801)); bad+= P(g).max()>pay*(1+1e-9)+1e-13
        if N>1 and not (2*k<V<2*k*((2*N-1)/(2*N-2))**2): bad+=1
        if not Wk(VN(k,N+1),k)/(N+1)<Wk(V,k)/N: bad+=1
    ck('rented: error, pay, no better capacity, bounds, falling pay',m<1e-7 and bad==0,(m,bad))
    ck('N=1 gives V1',abs(VN(.01,1)-(.02)**(1/3))<1e-12)
if part in ('all','4'):
    # 4 public capacity
    def BR(T,k,N):
        f=lambda lt:-(eq(np.append(np.full(N-1,T),np.exp(lt)))[2][-1]-k*np.exp(lt))
        g=np.log(T)+np.linspace(-6,4,41); i=np.argmin([f(x) for x in g]); o=minimize_scalar(f,bounds=(g[max(i-1,0)],g[min(i+1,40)]),method='bounded',options=dict(xatol=1e-10)); return np.exp(o.x)
    print('public capacity: k N  V_public  V_private  formula(small k)')
    for k in (1e-1,1e-2,1e-3,1e-4,1e-5):
        for N in (1,2,3,5):
            T0=c(VN(k,N))/(N*VN(k,N)*np.sqrt(2*k/VN(k,N)))
            x=brentq(lambda lt:np.log(BR(np.exp(lt),k,N))-lt,np.log(T0)-2,np.log(T0)+1,xtol=1e-7)
            Vp=eq(np.full(N,np.exp(x)))[0]; M=2*N*N-2*N+1
            print(f'{k:.0e} {N} {Vp:.6g} {VN(k,N):.6g}',f'{k*(2*N-1)**2*M/(4*N*(N-1)**3):.6g}' if N>1 else f'{(2*k)**(1/3):.6g}')
if part in ('all','5'):
    # 5 table: rented capacity, entrants
    print('\nk phi N* V V_planner V1 same-bill')
    for k in (1e-2,1e-3,1e-4):
        for phi in (.2,.1,.01,.001):
            if Wk(VN(k,1),k)<phi: print(k,phi,'none'); continue
            N=1
            while Wk(VN(k,N+1),k)/(N+1)>=phi: N+=1
            V=VN(k,N); V1=VN(k,1); pl=brentq(lambda v:Wk(v,k)-phi,2*k,V1); bill=N*phi+c(V)*np.sqrt(2*k/V)
            sb=brentq(lambda v:phi+c(v)*np.sqrt(2*k/v)-bill,2*k*1e-3,V)
            print(k,phi,N,*(f'{x:.5g}' for x in (V,pl,V1,sb)))
    print('sqrt law:',[(phi,max(n for n in range(1,3000) if Wk(VN(1e-3,n),1e-3)/n>=phi)/np.sqrt(c(2e-3)*(1-2e-3)/((2-2e-3)*phi))) for phi in (1e-2,1e-4,1e-6)])
