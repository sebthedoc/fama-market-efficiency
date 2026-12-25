"""Numbers of the section on rivals. Value +-1, new in every block, noise one. vh(s): mean error of a block at the loading s. Runs in seconds."""
import numpy as np
from scipy.optimize import brentq
g,w=np.polynomial.hermite_e.hermegauss(80); w=w/w.sum(); t,wt=np.polynomial.legendre.leggauss(80); t=(t+1)/2; wt=wt/2
vh=lambda s:(wt[:,None]*w*(1-np.tanh(s*s*t[:,None]+s*np.sqrt(t[:,None])*g)**2)).sum()
V,k=.5,.05; s=brentq(lambda x:vh(x)-V,.1,9); b=np.sqrt(2*k/V)
print('V*',V,'2k',2*k,'roots',V**.5,(2*k)**.5,'loading s',s,'share of full speed b',b,'agreed net pay per unit of capacity',V*b*(1-b),'if nobody answered, full speed',V/2-k)
print('best secret capacity at full speed on the agreed error: net per unit',V/2-k)
for N,h in((5,100),(5,1600),(20,1600),(20,25600)): T=s/(b*N); print('N',N,'h',h,'T',T,'T root h',T*h**.5)
sS=np.sqrt(np.log(2)/k/(1-2/5)); print('punishing loading, N=5:',sS,'error',vh(sS),' N>=3:',np.sqrt(3*np.log(2)/k))
z0=.5*(1-np.sqrt(1-V))**2; Ga=np.log(2)/s; s1=s/2+3*Ga/z0; print('hidden truth: z0',z0,'Gamma',Ga,'loading of the others that costs her 2 Gamma',s1)
# identity: revenue of an extra order, checked by simulation on paths
rng=np.random.default_rng(1); n,m=20000,1000; dt=1/m; Y=np.zeros(n); u=np.zeros(n); q=np.zeros(n)
for i in range(m):
    e=1-np.tanh(s*Y); dZ=rng.standard_normal(n)*dt**.5; x=1.5*e-.4*np.sin(5*i*dt); u+=e*(x*dt+dZ); q+=e*e*dt; Y+=(s+x)*dt+dZ
r=np.log(2)/s-np.log1p(np.exp(-2*s*Y))/s-s/2*q; print('identity: means %.4f %.4f, sd of difference %.4f'%(u.mean(),r.mean(),(u-r).std()))
for N in(5,20): T=s/(b*N); r=(1-b)*T*V/V**.5; print('N',N,'a cheater at full speed adds per block',(1-b)*T*V,'noise',V**.5,'ratio/root H',r,'after 100, 1600, 25600 blocks',10*r,40*r,160*r)
