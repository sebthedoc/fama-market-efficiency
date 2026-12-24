"""Checks for Section N4, nu=sigma=Sigma0=1, lot with free trading; clock rho=1-exp(-2t).
(A) book's equilibrium for the binary law: profit kappa*Gmax and share 0.4726, from simulated paths.
(B) hidden profit E[v N]*sigma/sqrt(2nu) for other couplings is lower. (C) a public order a(t) at a Gaussian lot, priced correctly:
the trader gains by steering the error (the price ignores the public order), so this is no equilibrium."""
import numpy as np
rng=np.random.default_rng(7); n=100000; m=1500
from scipy.stats import norm
rho=1-(1-np.linspace(0,1,m+1))**2; rho[-1]=1
def run(kind):
    xi=rng.normal(size=n); v=np.sign(xi) if kind=='bin' else xi
    z=np.zeros(n); prof=0; share=0; s0=1.
    for i in range(m):
        r0,r1=rho[i],rho[i+1]; dr=r1-r0
        p=2*norm.cdf(z/np.sqrt(1-r0))-1 if kind=='bin' else z
        s=np.sqrt(1-r0); s1=np.sqrt(max(1-r1,0))
        # payoff e^{-t} y (v-p) dt = (dZ drift)(v-p)/lambda0 ; drift of Z in the clock: (xi-z)/(1-rho)
        prof+=np.mean((xi-z)*(v-p))*dr/(1-r0)/np.sqrt(2)
        share+=np.mean((v-p)**2)*(s-s1)
        z=z+(xi-z)*dr/(1-r0)+np.sqrt(dr*(1-r1)/(1-r0))*rng.normal(size=n)
    return prof,share
G=1/np.sqrt(2)
for k,ka,ph in (('gauss',1,1/3),('bin',np.sqrt(2/np.pi),1-4*(np.sqrt(2)-1)/np.pi)):
    a,b=run(k); print('(A)',k,'profit/Gmax',round(a/G,4),'theory',round(ka,4),' share',round(b,4),'theory',round(ph,4))
for c in (1,.9,.5): print('(B) binary, correlation of the driving normal with the monotone one',c,': profit/Gmax',round(c*np.sqrt(2/np.pi),4))
# (C) Gaussian, public order a(t)=1 on t<T0; price moves only with Q minus the public order: de=-lam(y dt+dB)
T=8.;N=1600;dt=T/N;t=np.arange(N)*dt;lam=np.sqrt(2)*np.exp(-t);e0=rng.normal(size=n)
for steer in (0,1.,2.):
    e=e0.copy();pay=np.zeros(n)
    for i in range(N):
        b=np.sqrt(2)*np.exp(t[i])                 # Kyle's beta
        y=b*e if not (steer and t[i]<1) else b*e-steer  # sells more early, so the later error is higher
        a=1. if t[i]<1 else 0.
        em=e-.5*lam[i]*y*dt
        pay+=np.exp(-t[i])*(a+y)*em*dt
        e=e-lam[i]*(y*dt+np.sqrt(dt)*rng.normal(size=n)) if b*lam[i]*dt<1 else e
    print('(C) steering',steer,'profit/Gmax',round(pay.mean()/G,4),'+-',round(pay.std()/G/np.sqrt(n),4))
