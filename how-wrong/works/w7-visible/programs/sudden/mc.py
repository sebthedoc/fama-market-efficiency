"""Simulation: sure yearly gain after the bill of a small corrector in the ample outcome; theory: 0 for the best plan, below 0 for others."""
import numpy as np
from ample import *
r=np.random.default_rng(3);w,g,chi,la,nu=.25,3,.02,.1,.2;f0=2.;n=150;Tm=3.;dt=Tm/n
f=f0*np.exp(-nu*(np.arange(n)+.5)*dt);E=np.array(gapof(list(f),w,g,chi,la,nu))
q=[solve(e,w,g,chi,la) for e in E];th=[x[0] for x in q];m=[x[1] for x in q];N=400000;tau=r.exponential(1/la,N)
Ls={k:np.zeros(N) for k in (1,.5,1.6)}
for i in range(n):
    op=tau>i*dt;d=np.clip(tau-i*dt,0,dt);Z=r.standard_normal(N);hit=op&(tau<(i+1)*dt)
    for k,L in Ls.items():
        t=k*th[i];L+=op*(t*m[i]*d-.5*t*t*w*w*d+t*w*np.sqrt(d)*Z-chi*d)+np.where(hit,np.log(1+t*E[i]),0)
print('w,g,chi,la,nu',w,g,chi,la,nu,'f0',f0,'years',Tm,'paths',N)
for k,L in Ls.items():
    x=np.exp((1-g)*L);print('position x',k,'sure gain a year %.5f +- %.5f'%(np.log(x.mean())/(1-g)/Tm,x.std()/x.mean()/np.sqrt(N)/(g-1)/Tm))
