# check: long shot, evidence per thing from orders for small x; and alike values: LLR spread grows like n*rho*x
import numpy as np
rng=np.random.default_rng(4)
z=np.linspace(-9,9,20001);w=np.exp(-z*z/2);w/=w.sum()
for x in(.05,.1,.25):
    a=np.sqrt(x)*z;L=.05*np.exp(a-x/2)+.95*np.exp(-a-x/2);print("long shot x",x,"evidence/x",round(-(w*np.log(L)).sum()/x,3))
# alike: v normal, sd 1, corr rho; orders y_i=v_i*sqrt(x)+z_i in K. highest typical error of kind mean, share of its sd
for rho in(.2,.5):
  for n in(16,64,256):
    lc=1+(n-1)*rho; lo=1-rho; best=(0,)
    Z=rng.standard_normal((20000)); Q=rng.chisquare(n-1,20000)
    for x in np.geomspace(.001,6,80):
        D=np.log(9)-.5*np.log(1+x*lc)-.5*(n-1)*np.log(1+x*lo)+.5*Z**2*x*lc/(1+x*lc)+.5*Q*x*lo/(1+x*lo); g=1/(1+np.exp(-D))
        ew=((g*lc*np.sqrt(x)/(1+x*lc)*Z/np.sqrt(n))**2).mean()**.5/np.sqrt(lc/n); eo=((g*lo*np.sqrt(x)/(1+x*lo))**2*Q/(n-1)).mean()**.5/np.sqrt(lo)
        if ew>best[0]:best=(ew,x,eo)
    print("rho",rho,"n",n,"kind as a whole: highest error/its sd",round(best[0],2),"at x",round(best[1],4),"x*n*rho",round(best[1]*n*rho,2),"own part then",round(best[2],2))
# n long shots with one common fate: orders pool, average price as for one thing with x' = n x
for n in(1,16,256):
    X=np.geomspace(.1,12,80); b=(0,)
    for q in X:
        a=np.sqrt(q)*z;u=.05*np.exp(a-q/2);d=.95*np.exp(-a-q/2);L=u+d;g=.9*L/(.1+.9*L);m=24+80*(w*g*(u/L-.05)).sum()
        if m>b[0]:b=(m,q)
    print("common fate, n",n,"highest average price",round(b[0],1),"at x of one thing",round(b[1]/n,4))
