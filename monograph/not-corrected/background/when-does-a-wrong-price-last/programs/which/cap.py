"""No chance, small y, at most X staked: iterate the map (path of e -> B -> e) from the lowest path. From rest at e0, does the lowest foreseen path end? Against X_att=max over e<=k/y of X(e)=1-a/b(e)-e (a=v=1)."""
import numpy as np
def lowest(b0,be,e0,y,X,T=160.,dt=.01,it=400):
    N=int(T/dt);b=lambda e:b0+be*np.clip(e,0,1);B0=1-1/b(e0);x=B0;e=np.empty(N+1)
    for i in range(N+1): e[i]=max(x-X,0.);x+=dt*x*(b(e[i])*(1-x)-1)   # everything staked all the time: no path is lower

    for k in range(it):
        # B from e, exactly solved as a logistic by steps
        g=(b(e)-1)*dt;L=np.empty(N+1);B=np.empty(N+1);x=B0;B[0]=x
        for i in range(N):
            be_=b(e[i]);r=be_-1;x=x*np.exp(r*dt)/(1+be_*x*(np.expm1(r*dt)/r if abs(r)>1e-9 else dt));B[i+1]=x
        f=np.empty(N+1);p=min(B[-1],e0) if B[-1]>.5*B0 else max(B[-1]-X,min(B[-1],0));p=max(p,B[-1]-X);f[N]=p
        for i in range(N-1,-1,-1):
            p=p*(1-y*dt)+y*dt*e0;p=min(p,B[i],e0);p=max(p,B[i]-X);f[i]=p
        d=np.max(np.abs(f-e));e=f
        if d<1e-6: break
    return e,B,k
if __name__=="__main__":
    for b0,be,e0 in((.5,4,.45),(.5,4,.3),(.5,8,.4),(.7,5,.2)):
        g=np.linspace(1e-4,e0,4000);S=1-1/(b0+be*g)-g;XA=S.max();r=[]
        for X in(XA-.03,XA-.01,XA+.01,XA+.03):
            if X<S[-1]: r.append("X=%.3f below the stake at rest"%X);continue
            e,B,k=lowest(b0,be,e0,.0005,X);r.append("X=%.3f %s (%d)"%(X,"ENDS" if B[-1]<.01 else "lasts at %.3f"%e[int(len(e)*.6)],k))
        print("b0=%g beta=%g k/y=%g: stake at rest %.3f, X_att %.3f |"%(b0,be,e0,S[-1],XA)," ; ".join(r),flush=True)
