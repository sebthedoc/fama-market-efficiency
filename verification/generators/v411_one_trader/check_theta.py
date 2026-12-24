# exact rational check of the explicit certificate, t0=9/50
from fractions import Fraction as F
import numpy as np
t0=F(9,50); c=t0+F(4,3)*(1-t0+t0**2)/(1-t0); eps=F(3,4)*(1-t0**2)/(c+t0); w=c*t0; K=eps*(w+c*c)
r=2*eps+2*t0
lhs=[F(1,2),eps,2*eps*c-F(3,2),eps*c*c-1]; rhs=[F(1,2),F(1,2)*(r-2*t0),F(1,2)*(t0**2-2*t0*r),F(1,2)*t0**2*r]
print('c',c,'eps',eps,'w',w,'K=1+M',K,'identity',lhs==rhs,'r>1',r>1,'c>1',c>1)
th2=F(9,4)*(1-w)**2*3*w/K**2
print('theta^2',float(th2),'theta',float(th2)**.5,'>0.8716:',th2>F(8716,10000)**2)
th=F(8716,10000); g=lambda s:s**3-3*s+2*th
for lo,hi in((F(691,1000),F(692,1000)),(F(1279,1000),F(1280,1000))): print(float(lo**2),float(hi**2),g(lo)>0,g(hi)>0)
print('surplus',1.5*.8716**(2/3))
rng=np.random.default_rng(1);tf,cf,ef,wf,Kf=map(float,(t0,c,eps,w,K));p=lambda t:np.where(abs(t)<1,(3*t-t**3)/2,np.sign(t));worst=0
for _ in range(200000):
    a=np.exp(rng.normal(0,1.5,3))*rng.choice([-1,1],3);q=rng.dirichlet(np.ones(3)*.5);a=a-q@a;s=(q@a**2)**.5
    if s>1e-9: worst=max(worst,abs(q@p(a/s*wf**.5)))
print('largest |E p| over random 3-point laws',worst,'bound M',Kf-1,'two-point',(cf*p(tf)-tf)/(cf+tf))
