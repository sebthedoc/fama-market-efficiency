from gap import *
import time
# check 1: no bill, exact line E=cz
for m in(.5,1,2):
  for a in(.3,1,5):
    s=solve(m,1e-6,a); print('line',m,a,cinf(a,m),s['E'][200]/1.0,s['E'][1000]/5,beta(s),s['lam'])
# check 2: ample against its first-order equation q'=z tanh q-k
from scipy.integrate import solve_ivp
for m,k in((1,.5),(1,1),(1,2),(3,1)):
  s=solve(m,k,1e9); 
  sol=solve_ivp(lambda t,y:[y[0]and -(-0) or 0],(0,1),[0]) if 0 else None
  q=[np.arctanh(min(.999999,k/9.))]; 
  sol=solve_ivp(lambda z,q:[z*np.tanh(q[0])-k],(9,0),q,rtol=1e-10,atol=1e-12,dense_output=True)
  f=lambda z:m*np.sinh(sol.sol(z)[0])-1
  ze=brentq(f,1e-6,9) if f(0)>0 else 0
  print('ample',m,k,'edge',edge(s),ze,'E prime at 3',np.interp(3,s['z'],s['v']),m*np.sinh(sol.sol(3)[0]),'beta',beta(s))
t=time.time()
for h in(.01,.005,.0025):
  s=solve(1,1,1,h=h); print('grid',h,edge(s),border(s),beta(s),rate(s,3),half(s,3),time.time()-t)
s=solve(1,1,1,Z=7.); print('Z=7',edge(s),border(s),beta(s),rate(s,3),half(s,3))
