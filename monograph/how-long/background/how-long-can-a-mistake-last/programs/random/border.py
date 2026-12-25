"""Border of ample wealth: a against x at s=0 (x-1-ln x), first order in s^2, and full, with and without hedging term."""
from gap import *
for k in(.5,1,2,3):
  for sw in(.1,.2,.5,1):
    m=1/sw; eta=1/(m*k)**2; 
    for a in(.1,.3,1,3):
      x0=brentq(lambda x:x-1-np.log(x)-a,1,50)
      if x0*m*k>8: continue
      s=solve(m,k,a); x=border(s)/(m*k); x2=border(solve(m,k,a,hedge=False))/(m*k)
      f=lambda x:(x-1-np.log(x))*(1+sw**2/(2*x*x))+(eta-sw**2/2)/2*(1-1/x**2)
      print('k',k,'s/w',sw,'eta %.3f'%eta,'a',a,'x at s=0 %.3f'%x0,'full %.3f'%x,'without hedging %.3f'%x2,'| wealth needed at that x: s=0 %.3f first order %.3f'%(x-1-np.log(x),f(x)), '| edge in x %.3f, first order %.3f'%(edge(s)/(m*k),1+sw**2/2-eta))
