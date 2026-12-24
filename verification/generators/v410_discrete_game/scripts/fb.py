import numpy as np, ct2, sys
from scipy.optimize import fsolve
kap=float(sys.argv[1]) if len(sys.argv)>1 else .2**.5; sfx=sys.argv[2] if len(sys.argv)>2 else ''; m=ct2.m;a=ct2.a
for g0 in ([.477,-4.8,.534],[.48,-5.0,.53],[.47,-4.6,.54]) if not sfx else ([.57,-4.8,.4],[.57,-5.,.35],[.56,-4.9,.45],[.58,-4.7,.3]):
    X,inf,ier,msg=fsolve(ct2.resid,g0,args=(kap,),full_output=True,xtol=1e-11); print(X,"p*=%.6f"%(1-X[2]**2),max(abs(inf['fvec'])),ier,flush=True)
G,D0,rs=X; o,s,t=ct2.resid(X,kap,True)
ps=1-rs*rs
print("region II: FOC+ slack must be <=0:")
for r in np.linspace(.03,rs,8):
    gh,D,w=s.sol(r); p=1-r*r; g=gh*r; print("p %.4f g %.5f g/r %.4f D %.4f slack %.5f x- %.4f"%(p,g,gh,D,2*m*(1-p)-kap-g*w,-g/(p*(1-p))))
print("region I:")
for p in np.linspace(.5,ps,7):
    D=t.sol(p)[0]; Y=a*D/(2*(m-kap)); g=(G-m*(1-2*p)*Y)/m; Dp=-2*(m-kap)/g; gp=(2*Y*m-m*(1-2*p)*a*Dp/(2*(m-kap)))/m
    xh=Y-.5*gp+(a/2)*(1-2*p)/g; xp=xh+g/p; xm=xh-g/(1-p); print("p %.4f g %.5f D %.4f x+ %.4f x- %.4f"%(p,g,D,xp,xm))
d=np.loadtxt("out/stat3_h.015625%s.txt"%sfx); d=d[d[:,0]==d[-1,0]]; p=1/(1+np.exp(-d[:,1]))
for q in (.5,.6,.7,.8,.9,.95): 
    xp=np.interp(q,p,d[:,2]);xm=np.interp(q,p,d[:,3]); print("discrete h=1/64 p %.2f x+ %.4f x- %.4f g %.5f D %.4f"%(q,xp,xm,q*(1-q)*(xp-xm),np.interp(q,p,d[:,4]-d[:,5])))
np.save("out/fb_root%s.npy"%sfx,X)
