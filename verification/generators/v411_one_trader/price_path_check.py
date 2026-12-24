"""Section N18: (1) two phases for lasting news, free trading, against a concave programme. (2) the delayed scheme of (i), T=inf."""
import numpy as np, cvxpy as cp
from scipy.optimize import brentq
def grid(a,nu=1.,Sig=1.,S0=1.,L=12.,n=1500):
    t=L*np.linspace(0,1,n+1)**1.5;d=np.diff(t);tm=(t[1:]+t[:-1])/2;w=np.exp(-nu*tm);S=cp.Variable(n+1)
    h=Sig-2*a*(S[1:]+S[:-1])/2-cp.multiply(S[1:]-S[:-1],1/d)
    p=cp.Problem(cp.Maximize(cp.sum(cp.multiply(w*d,cp.sqrt(h)))),[S[0]==S0,h>=0,S>=0]);p.solve(solver=cp.CLARABEL)
    return p.value,t[np.argmax(S.value<1e-3)],h.value[np.searchsorted(tm,3.)]
for a in(0.,.5):
    k=2+4*a;f=lambda T:1+np.trapezoid(np.exp(2*a*(x:=np.linspace(0,T,20001)))*(1-np.exp(k*(T-x))),x)
    tau=brentq(f,1e-6,5);x=np.linspace(0,tau,20001);val=np.trapezoid(np.exp(-x)*np.exp(k*(tau-x)/2),x)+np.exp(-tau)
    print('a',a,'tau %.4f value %.5f'%(tau,val),'programme: value %.5f S<1e-3 at %.3f h(3)=%.4f'%grid(a))
print('eq for tau, a=0:',brentq(lambda T:np.exp(2*T)-1-2*T-2,1e-3,5))
# (2) p=mu, dmu=-a mu dt+dW, w=e^{-t}, h=5: revenue of the delayed scheme (Monte Carlo of order*mu), target int w
rng=np.random.default_rng(1);a=.5;H=5.;rho=.9;N=6000
for n in(20,80,320):
    m=80;dl=H/n;dt=dl/m;mu=rng.standard_normal(N);rev=np.zeros(N);Q2=np.zeros(N);QQ=0;zprev=None
    for k in range(n):
        db=np.zeros(N);zh=np.zeros(N);q=np.zeros(N)
        for j in range(m):
            s=1-rho**2*(j+.5)/m; b=rho/np.sqrt(dl)/s
            if zprev is not None:
                xo=b*(zprev-zh);rev+=np.exp(-(k*dl+j*dt))*xo*mu*dt
                dQ=xo*dt+rng.standard_normal(N)*np.sqrt(dt);zh+=b*s*dQ;q+=dQ
            g=rng.standard_normal(N)*np.sqrt(dt);mu+=-a*mu*dt+g;db+=g
        zprev=db/np.sqrt(dl)
        if k:QQ+=np.var(q)
    print('n',n,'revenue %.4f +- %.4f'%(rev.mean(),rev.std()/np.sqrt(N)),'rho*int w %.4f'%(rho*(1-np.exp(-H))),'flow variance/time %.4f'%(QQ/(H-dl)))
x=(np.arange(10**6)+.5)/1e6;print('two values, constant rate: share %.5f'%np.mean(1-2/np.pi*np.arcsin(1-x**2)))
