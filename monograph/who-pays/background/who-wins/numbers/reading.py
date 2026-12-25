"""Section 10: how far the reading of the pay from ONE record misses; what uninformed orders in step with the news do to the
reading; the waiting time of Theorem 10.5 for the example. Runs in seconds."""
import numpy as np
from math import sqrt,log
def two_state(b=1.3,N=4000,H=40.,dt=.0025,seed=8):
    r=np.random.default_rng(seed);mu=np.where(r.random(N)<.5,1.,-1.);p=np.zeros(N);seen=np.zeros(N);true=np.zeros(N);q=np.exp(-dt)
    for k in range(int(H/dt)):
        x=b*(mu-p);dI=x*dt+sqrt(dt)*r.standard_normal(N);true+=x*(mu-p)*dt
        new=q*np.tanh(np.arctanh(np.clip(p,-1+1e-13,1-1e-13))+b*(dI+b*p*dt))
        seen+=(new-q*p)*dI;p=new;mu=np.where(r.random(N)<(1-q)/2,-mu,mu)
    return seen/H,true/H
s,t=two_state()
print('pay, 4000 records of 40 lives: seen %.3f, true %.3f; typical miss of one record against the mean %.3f, against its own true pay %.3f'%(s.mean(),t.mean(),s.std(),(s-t).std()))
def normal(rho,b,N=4000,H=40.,dt=.0025,seed=9):
    """d mu=-a mu dt+sqrt(2)dW, a=1, V0=1; uninformed orders rho dW+sqrt(1-rho^2)dZ; X=b(mu-p); public filter (correlated noises), from the stationary V"""
    S=2.
    # V: S-2V-(b V+rho sqrt S)^2=0
    from scipy.optimize import brentq
    V=brentq(lambda v:S-2*v-(b*v+rho*sqrt(S))**2,0,1);L=b*V+rho*sqrt(S)
    r=np.random.default_rng(seed);p=sqrt(1-V)*r.standard_normal(N);mu=p+sqrt(V)*r.standard_normal(N);seen=np.zeros(N);true=np.zeros(N)
    for k in range(int(H/dt)):
        dW=sqrt(dt)*r.standard_normal(N);dU=rho*dW+sqrt(1-rho**2)*sqrt(dt)*r.standard_normal(N)
        x=b*(mu-p);true+=x*(mu-p)*dt;dQ=x*dt+dU;dp=L*dQ;seen+=dp*dQ;p=p-p*dt+dp;mu=mu-mu*dt+sqrt(S)*dW
    return V,seen.mean()/H,true.mean()/H,rho*sqrt(S)
for rho,b in ((0,0),(.1,0),(.3,0),(0,1.3),(.1,1.3)):
    print('normal news, uninformed orders with correlation %.1f to the news, informed strength %.1f: V %.3f, seen %.3f, true %.3f, rho*sigma*sqrt(Sigma) %.3f'%((rho,b)+normal(rho,b)))
c=1/sqrt(8);print('waiting: ceiling',1/(4*c)+2*c,'K',2*c*sqrt(2)+2,'Fbar',c+1,'H for 5 per cent at eta=.5:',log(20)*2*9/.25)
