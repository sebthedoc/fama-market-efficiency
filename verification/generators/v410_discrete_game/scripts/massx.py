# invariant probability (free-boundary solution) and discrete profile of beliefs beyond the first failing node
import numpy as np, ct2
a=.25;X=np.load("out/fb_root.npy");kap=.2**.5;o,s,t=ct2.resid(X,kap,True);G,D0,rs=X;m=2**.5
r=np.linspace(1e-3,rs,20001);gh=s.sol(r)[0];g=gh*r;p=1-r*r
I=a*(1-2*p)/g**2;dp=2*r
ex=np.concatenate([[0],np.cumsum(.5*((I*dp)[1:]+(I*dp)[:-1])*np.diff(r))]) # int from p down: sign handled below
n=np.exp(-(ex-ex[-1]))/g**2*dp  # density in r, normalised to 1/g^2 at p*
ps=1-rs*rs;p1=np.linspace(.5,ps,4001);D=t.sol(p1)[0];Y=a*D/(2*(m-kap));g1=(G-m*(1-2*p1)*Y)/m
I1=a*(1-2*p1)/g1**2;e1=np.concatenate([[0],np.cumsum(.5*(I1[1:]+I1[:-1])*np.diff(p1))]);n1=np.exp(e1-e1[-1])/g1**2
tr=lambda f,x:np.sum(.5*(f[1:]+f[:-1])*np.diff(x))
Z=tr(n1,p1)+tr(n,r)+n[0]*r[0]
for q in (.99,.9965,.998): k=r*r<=1-q; print("P(max(p,1-p) > %.4f) = %.4f"%(q,(tr(n[k],r[k])+n[0]*r[0])/Z))
