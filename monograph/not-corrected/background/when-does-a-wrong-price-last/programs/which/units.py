"""Units that answer: h'=mu(rho e-h). From rest at k/y (F(k/y)>a, b(0)<a): does an ending path exist too? Damped iteration of the map path->path; residual = largest change of the undamped map."""
import numpy as np
from scipy.signal import lfilter
def solve(b0,be,e0,y,rho,mu,T,dt=.02,it=1500,w=.25):
    N=int(T/dt);t=np.arange(N+1)*dt;b=lambda e:np.maximum(b0+be*e,0);B0=1-1/b(e0);h0=rho*e0
    e=-h0*np.exp(-mu*t);disc=np.exp(-y*t);best=1
    for k in range(it):
        x=np.empty(N+1);x[0]=B0;c=B0;r=(b(e)-1)*dt;E=np.exp(r);q=b(e)*np.where(abs(r)>1e-9,(E-1)/np.where(abs(r)>1e-9,r,1),1)*dt
        for i in range(N): c=c*E[i]/(1+q[i]*c);x[i+1]=c
        a=np.exp(-mu*dt);h=lfilter([0,(1-a)*rho],[1,-a],e)+h0*np.exp(-mu*t);n=x-h
        g=disc*(e0-n);S=np.maximum.accumulate(g[::-1])[::-1];f=e0-np.maximum(S,0)/disc
        d=np.max(np.abs(f-e));
        if d<1e-6: return t,f,x,h,d,k
        e=e+w*(f-e)
    return t,f,x,h,d,k
if __name__=="__main__":
    print("b0 beta k/y | rho mu y | F(k/y)-a | residual | error today, lowest later, last | share last | lowest price")
    for b0,be,e0 in((.5,4,.3),(.5,8,.25),(.7,6,.2)):
        for rho in(.2,.5,.9,1.5):
            for mu in(.2,2.):
                for y in(.002,.05):
                    Fv=(b0+be*e0)*(1-(1+rho)*e0)-1
                    if Fv<=0: continue
                    t,e,B,h,d,k=solve(b0,be,e0,y,rho,mu,150.)
                    print("%.1f %g %.2f | %.1f %.1f %.3f | %+.2f | %.0e (%d) | %.3f %.3f %.3f | %.4f | %.3f"%(b0,be,e0,rho,mu,y,Fv,d,k,e[0],e.min(),e[int(.8*len(e))],B[int(.8*len(e))],1+e.min()),flush=True)
