"""Section 10, example: a value that switches between 1 and -1 (a=1, one switch in two units of time on average), sz=1,
traders order X=b(mu-p), the price is the exact filter. 4,000 paths of length 40, start p=0. Also contracts at even odds, Section 3."""
import numpy as np
from math import sqrt,pi
def run(b,N=4000,H=40.,dt=.0025,seed=4):
    r=np.random.default_rng(seed);n=int(H/dt)
    mu=np.where(r.random(N)<.5,1.,-1.);p=np.zeros(N);mv=np.zeros(N);cq=np.zeros(N);pay=np.zeros(N);P=0.;m2=np.zeros(N)
    q=np.exp(-dt)
    for k in range(n):
        dZ=sqrt(dt)*r.standard_normal(N);x=b*(mu-p)
        pay+=x*(mu-p)*dt;P+=(p*p).mean()*dt
        # flow with a known part taken out is x dt+dZ; Bayes rule for two states with drifts b(1-p), b(-1-p)
        dI=x*dt+dZ
        new=np.tanh(np.arctanh(np.clip(p,-1+1e-13,1-1e-13))+b*(dI+b*p*dt))
        new*=q
        mv+=(new-q*p)**2;cq+=(new-q*p)*dI
        p=new;mu=np.where(r.random(N)<(1-np.exp(-dt))/2,-mu,mu)
    return dict(P=P/H,move=(mv/H).mean(),allowed=2*P/H,one_path=(mv/H).std(),pay_seen=(cq/H).mean(),pay_true=(pay/H).mean())
if __name__=='__main__':
    for b in (1.29,1.3):
        d=run(b);print(b,{k:round(float(v),3) for k,v in d.items()})
        print('  price exaggerates by a fifth: moves',round(1.44*d['move'],3),'error allows',round(2*(2.4-1.44)*d['P'],3),'difference',round(1.44*d['move']-2*(2.4-1.44)*d['P'],3))
