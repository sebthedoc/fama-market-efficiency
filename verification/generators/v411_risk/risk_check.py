import numpy as np
from scipy.optimize import brentq, minimize_scalar
r=np.random.default_rng(3)
# --- A. gains settled at the value, CARA gamma, quadratic cost T
def eq(a,S,s,T,g):
    c=lambda V:s*np.sqrt(S-2*a*V); om=lambda V:s*s*(1/c(V)-1/(T*V))
    lo=brentq(lambda V:c(V)-T*V,1e-12,(S/2/a if a>0 else 1e9)*(1-1e-13)); hi=(S/2/a*(1-1e-10) if a>0 else 1e9)
    F=lambda V:c(V)**2/(2*T*V*V)-a*om(V)-g*om(V)**2*(S-a*V)
    V=brentq(F,lo,hi,xtol=1e-15); return V,lo,om(V)*(S-a*V),c,om
def CE(a,S,s,T,g,V):  # linear rule beta=c/V with its fair price, long run certainty equivalent
    c=s*np.sqrt(S-2*a*V);be=c/V;k=S/V-a;m=be-be*be/(2*T);d=k*k+4*g*m*k*V
    return (np.sqrt(d)-k)/(2*g) if d>=0 else -np.inf
print('gamma : V_eq, V_lower(c=TV), V_peak0 | value from HJB, CE of linear rule | argmax_V CE (commitment), its CE')
for a,T in ((1.,5.),(1.,50.),(.2,5.)):
    for g in (1e-6,.3,3.,30.,3000.):
        V,lo,rho,c,om=eq(a,1.,1.,T,g);o=minimize_scalar(lambda v:-CE(a,1.,1.,T,g,v),bounds=(1e-6,.5/a*(1-1e-9)),method='bounded',options=dict(xatol=1e-12))
        print('a=%.1f T=%2d g=%8.4g : %.6f %.6f | %.8f %.8f | %.6f %.8f'%(a,T,g,V,lo,rho,CE(a,1,1,T,g,V),o.x,-o.fun))
for _ in range(3):
    S,s,T,g=np.exp(r.normal(0,.7,4));V,lo,rho,c,om=eq(0,S,s,T,g);c0=s*np.sqrt(S);print('a=0: V',V,'formula c0/T+c0/(s sqrt(2 T g))',c0/T+c0/(s*np.sqrt(2*T*g)))
print('free trading, gamma=5, a=1: CE at V=.1,.01,.001,1e-5 (c0=1):',[round(CE(1,1,1,1e18,5,v),5) for v in (.1,.01,.001,1e-5)])
# variance rate of gains, simulation
a,S,s,V=1.,1.,1.,.2;c=np.sqrt(S-2*a*V);be=c/V;la=c;N=20000;dt=.002;n=5000;e=r.normal(0,np.sqrt(V),N);G=np.zeros(N)
for i in range(n): G+=be*e*e*dt; e+=-(a+la*be)*e*dt+np.sqrt(dt*(S+la*la))*r.normal(size=N)
print('variance rate of gains: sim %.4f, 2c^2V/(S-aV)=%.4f ; mean %.4f c=%.4f'%(G.var()/(n*dt),2*c*c*V/(S-a*V),G.mean()/(n*dt),c))
# --- B. position: cycles of the covariance (a=0, Sigma=sigma=1,V=1,c=1). product E x^2 * E N^2 against 4
def cyc(Dh,Dl,tau,m=4000):
    # phases: high s=-sqrt(1+q^2) for time th, down s=sd, low s=+sqrt(1+q^2) time tl, up s=0 ; q=C (lambda C/V)
    def run(th,C0):
        C=C0;t=X=Zi=n2=ub=0.;D=Dh
        def step(sf,cond,h):
            nonlocal C,D,t,X,Zi,n2,ub
            while cond():
                q=C;S_=sf(q);u=S_-q;X+=((1-S_)**2/D)*h;Zi+=(D+C*C)*h;n2+=(1-u)**2*h;ub+=u*h
                D+=(1-S_**2+q*q)*h;C+=u*h;t+=h
        t0=t;step(lambda q:-np.sqrt(1+q*q),lambda:t<th,tau/m)
        for lev in np.geomspace(Dh,Dl,80)[1:]: step(lambda q:3.,lambda:D>lev,lev/400)
        t1=t;step(lambda q:np.sqrt(1+q*q),lambda:t<t1+tau,tau/m)
        for lev in np.geomspace(Dl,Dh,80)[1:]: step(lambda q:0.,lambda:D<lev,lev/400)
        return C-C0,t,X/t+1,Zi/t,n2/t,ub/t
    th=brentq(lambda th:run(th,0.)[0],tau*.2,tau*3,xtol=tau*1e-4,maxiter=30)
    # centre C
    return run(th,tau/2)
for Z,eps,k in ((1e-2,.5,.5),(1e-3,.3,3),(1e-4,.2,10),(1e-6,.1,60),(1e-8,.05,400)):
    Dh=2*Z;Dl=eps*Dh;d,t,X,Zb,n2,ub=cyc(Dh,Dl,k*Z);P=(np.sqrt(X*Zb)+n2/2)**2
    print('Z~%.0e: closure %.1e  mean u %.1e  mean(1-u)^2 %.3f  E y^2*E n^2 %.4f  product %.4f  (bound 4)'%(Z,d,ub,n2,X*Zb,P))
