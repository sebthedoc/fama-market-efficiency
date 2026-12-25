"""Sizes of the disturbances of a regression half-life; largest rates; share of the first Hermite term; pooled pairs; short samples."""
import sys
from gap import *
from scipy.special import erf
def w1(s): return mean(s['z'],s['z']*s['E'])**2/mean(s['z'],s['E']**2)
def lag(s,t,n=0.):
    x,w=np.polynomial.hermite_e.hermegauss(150); w=w/w.sum(); f=lambda y:np.sign(y)*np.interp(abs(y),s['z'],s['E']); r=np.exp(-t)
    c=(w*f(x)*(f(r*x[:,None]+np.sqrt(1-r*r)*x[None])@w)).sum(); return -np.log(c/((w*f(x)**2).sum()+n*n))/t
p=sys.argv[1]
if p=='max':
  for sw in(.1,.5,1,2):
    b,k=max((beta(solve(1/sw,k,1e9,h=.01)),k) for k in np.arange(.05,2.01,.05)); print('s/w',sw,'largest rate at lag 0, ample: %.4f at k %.2f'%(b,k))
  for sw,k in((1,.7),(2,1.1)):
    print('s/w',sw,'k',k,'a, lag 0:',[(a,round(float(beta(solve(1/sw,k,a,h=.01))),4)) for a in(.1,1,3,10,1e9)])
  print('s=w edge by k',[(round(k,2),round(float(edge(solve(1,k,1e9,h=.0025))),4)) for k in(.6,.64,.66,.67,.68,.7,.8)])
if p=='table':
  for a in(.01,.3,1,3,1e9):
    s=solve(1,.5,a); print('s=w k=.5 a %g'%a,'rate lag 0 %.3f'%beta(s),'lags .3,1:',[round(float(lag(s,t)),3) for t in(.3,1)],'noise .1:',[round(float(lag(s,t,.1)),2) for t in(.3,1)],'noise .2:',[round(float(lag(s,t,.2)),2) for t in(.3,1)],'share w1 %.4f'%w1(s))
  print('smallest w1 over short and ample cases',min(w1(solve(1/sw,k,a,h=.01)) for sw in(.5,1,2) for k in(.2,.5,1.1) for a in(.1,1,3,1e9)),'2/pi',2/np.pi)
  c=np.linspace(1e-3,6,60000); A=erf(c/2**.5); B=A-2*c*np.exp(-c*c/2)/np.sqrt(2*np.pi)+c*c*(1-A); q=A**2/B
  print('clip at c: corr^2 with f, smallest',q.min(),'rising in c',bool((np.diff(q)>-1e-9).all()),'ln(pi/2)',np.log(np.pi/2))
  n=np.array([.2,1.])
  for K in(1e-6,1,1e4):
    W=np.array([cinf(x*K,1.) for x in n])**2/n; W/=W.sum(); print('pooled half-life K',K,[round(np.log(2)/((W*n).sum() if t==0 else -np.log((W*np.exp(-n*t)).sum())/t),2) for t in(0,1,2)])
if p=='sample':
  rng=np.random.default_rng(77); r=np.exp(-.35/12); J=4000; S={'none':solve(1,.5,.001),'ample':solve(1,.5,1e9)}
  for yrs in(10,20,50):
    y=rng.standard_normal(J); Y=[y]
    for _ in range(12*yrs): y=r*y+np.sqrt(1-r*r)*rng.standard_normal(J); Y.append(y)
    Y=np.array(Y)
    for nm,s in S.items():
      e=np.sign(Y)*np.interp(abs(Y),s['z'],s['E']); a=e[:-1]-e[:-1].mean(0); b=e[1:]-e[1:].mean(0); q=(a*b).sum(0)/(a*a).sum(0); h=np.log(2)/((1-q)*12)
      print(yrs,'years',nm,'median half-life %.2f'%np.median(h),'middle 80%% of estimates %.2f to %.2f'%tuple(np.quantile(h,[.1,.9])),'(true 1.98)')
