"""Numbers of the sections 'A charge for each trade' and 'Stakes as small as one likes'. Floating point. python3 check_s5_s6.py > check_s5_s6.out"""
import numpy as np
from math import sqrt,exp,log
from scipy.optimize import brentq
rng=np.random.default_rng(1)
print('== charge 1, random walk: c0=sz sqrt(Sigma), delta=c0/speed limit; threshold, typical miss, split of the payers\' loss')
def thr(N,k,d): return brentq(lambda t:(t-k)*(1-1/N+d/t)-d/N,k*(1+1e-14),k+d/(N-1)+1e-9)
def V(t,d): return (t**3/3+t*t*d+2*t*d*d+2*d**3)/(t+d)
for N in (2,10):
    for d in (1.,.3,.1,.03,.01,.001):
        t=thr(N,1.,d); share=1/(t+d); print('N %d delta %.3f threshold %.4f V %.4f miss %.3f | to the charge %.3f to the traders %.3f (formula %.3f)'%(N,d,t,V(t,d),sqrt(V(t,d)),share,1-share,N*(t-1)/t))
print('limit: V 1/3, miss %.4f'%sqrt(1/3))
print('== the gap simulated, N=2, charge 1, delta .3, Sigma=sz=1 (4000 paths)')
d=.3;t=thr(2,1.,d);R=1/d;n=4000;dt=5e-5;e=rng.uniform(-1,1,n);acc=[];vol=[]
for i in range(int(12/dt)):
    x=R*np.sign(e)*(abs(e)>t); e=e-x*dt+rng.normal(size=n)*sqrt(2*dt)
    if i*dt>4 and i%200==0: acc.append((e*e).mean()); vol.append((abs(x)).mean())
print('V %.4f against %.4f; volume %.4f against %.4f'%(np.mean(acc),V(t,d),np.mean(vol),1/(t+d)))
print('== reversion (thm on the determined error): eta and the limits over charge^2')
for a in (.05,.5):
    for k in (.1,.5): h=2*a*k*k/3; print('a',a,'charge',k,'eta %.4f'%h,'%.4f to %.4f'%(1/3/(1+h),1/3/(1-h)))
print('== two values 90 and 110, charge 3 (computed table): typical miss = 10 sqrt(V)')
for nm,v in (('two, 10',.2624),('two, 100',.02149),('one, 10',.590),('one, 100',.530)): print(nm,'%.2f'%(10*sqrt(v)))
print('== stakes, one round: (exp(2gk)-1)/g, k=.02')
for g in (.01,1.,10.,50.): print('g',g,'V %.4f over 2k %.3f'%((exp(2*g*.02)-1)/g,(exp(2*g*.02)-1)/g/.04))
g,k=10.,.02;W=(exp(2*g*k)-1)/g; z=rng.normal(size=4000000)*sqrt(W); print('certainty equivalent of e^2/2 by simulation %.5f against k %.5f'%(-log(np.exp(-g*z*z/2).mean())/g,k))
print('== stakes, settled at their dates: V=2k+2gk^2/beta, beta=Sigma/V-a; Sigma=1,a=.5')
for g in (1.,10.):
    for k in (.1,.05,.02,.01,.005):
        f=lambda v:2*k+2*g*k*k/(1/v-.5)-v; v=brentq(f,2*k,1.); print('g',g,'k',k,'V %.6f  (V-2k)/(4 g k^3/Sigma) %.4f'%(v,(v-2*k)/(4*g*k**3)))
g,k=10.,.05; v=brentq(lambda v:2*k+2*g*k*k/(1/v-.5)-v,2*k,1.); b=1/v-.5; n=100000;dt=.002;H=6.;e=rng.normal(size=n)*sqrt(v);I=np.zeros(n);L=[]
q=exp(-b*dt)
for i in range(int(H/dt)):
    e2=q*e+sqrt(v*(1-q*q))*rng.normal(size=n); I+=dt*(e*e+e2*e2)/4; e=e2
    if (i+1)*dt in (3.,6.) or i==int(3/dt)-1 or i==int(H/dt)-1: L.append(-log(np.exp(-g*I).mean())/g)
print('certainty equivalent per unit of time by simulation %.5f against k %.5f (between 3 and 6)'%((L[-1]-L[0])/3,k))
