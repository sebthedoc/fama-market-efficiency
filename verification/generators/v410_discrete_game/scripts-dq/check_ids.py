"""Numerical check of every identity used in the existence proof, on random trajectories (derivatives by differences)."""
import numpy as np
from laws import run
rng=np.random.default_rng(1); worst={}
def rec(n,a,b): worst[n]=max(worst.get(n,0),float(np.max(np.abs(a-b)/(1+np.abs(a)+np.abs(b)))))
for _ in range(60):
    k=rng.uniform(.02,.97); c=1-k; G=np.exp(rng.uniform(-3,1)); d=2*G*(1+rng.uniform(0,.5)); T=4.; t=np.linspace(0,T,4001)
    # stop at exit
    lo=.0
    for T in np.linspace(.2,4,39):
        y=run(k,G,d,T)[:,-1]
        if y[0]>1.97 or y[2]>-1e-3 or y[3]*(2/y[0]-k)<.5*c: break
        lo=T
    if lo<.4: continue
    t=np.linspace(0,lo,8001); q,z,D,y=run(k,G,d,lo,t); h=t[1]; b=2/q-k; g=b*z/q**2; p=1/q; s=2*p-1; P=G-D/2; F=b*y; eta=-D/2/c; L=g+s*eta-G; w=y-q; TT=P*y+D-.5*b*b*z
    dd=lambda f:(f[:-4]-8*f[1:-3]+8*f[3:-1]-f[4:])/(12*h); m=slice(402,-2); I=slice(400,None)
    K=(G-g-D/2)*F+b*D
    rec('K=b^2F_t/2',(.5*b*b)[m]*dd(F)[I],K[m]); rec('K second form',K,b*eta*(F-2*c)-L*F)
    rec('L_s',(dd(L)[I]/dd(s)[I]),(L/b+g/p+s*(F-2*c)/(4*c*g))[m]); rec('w',(.5*b*b)[m]*dd(w)[I],TT[m])
    rec('T',dd(TT)[I],(2*P/b**2*TT+w*(1-(y+q)/2)+2*b*z*z/q**2)[m])
    # HJB in p for both W: U identity
    Wm=-t; Wp=D-t; dp=dd(p)[I]; U=p*Wp+(1-p)*Wm; U1=(p*(y-1)*(-b/g)+(1-p)*(b/g)+D)[1:]; U1=np.r_[np.nan,U1]; U2=dd(U1)[I]/dp; rec('U eq',(.5*g*g)[m]*U2-(s/2*U1)[m],(G-g*b/p)[m]); rec('U1',dd(U)[I]/dp,U1[m])
for a,b in worst.items(): print("%-14s max relative error %.1e"%(a,b), "PASS" if b<1e-5 else "FAIL")
raise SystemExit(0 if all(b < 1e-5 for b in worst.values()) else 1)
