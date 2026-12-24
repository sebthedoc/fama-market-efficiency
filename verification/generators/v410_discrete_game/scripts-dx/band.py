"""(1) best reply to the linear price rule dp=-a p dt+lam dQ: exact smooth-fit band B, small-k constant; (2) posterior stays the prescribed shape
for a Brownian fundamental (particle check); (3) entropy bound against the exact two-state solution and the three-state runs."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
# units Sigma=sigma_z=1, a small; V0=1/(2a), vk^2=2k
def band(a,vk,lam):
    s2=.5*(1+lam**2)   # s2 w' - a e w = Gam ; w = Gam*u, u solves with rhs 1
    def f(B):
        r=solve_ivp(lambda e,y:[(1+a*e*y[0])/s2],[0,B],[0],rtol=1e-11,atol=1e-13); u=r.y[0,-1]; du=(1+a*B*u)/s2; G=1/(lam*du); return lam*G*u-(B-vk),G
    B0=(3*vk/(2*a))**(1/3); B=brentq(lambda B:f(B)[0],.3*B0,3*B0); G=f(B)[1]
    e=np.linspace(-B,B,20001); d=np.exp(-a*e*e/(2*s2)); return B,G,np.trapezoid(d*e*e,e)/np.trapezoid(d,e)
print("k/V0       B^3/(3 vk V0)  V/(k V0^2)^(1/3)   (2/3)^(1/3)=%.6f"%((2/3)**(1/3)))
for kk in (1e-2,1e-3,1e-4,1e-6,1e-8):
    a=.5;V0=1/(2*a);k=kk*V0;vk=(2*k)**.5; V=0
    for _ in range(60): lam=(1-2*a*V)**.5; B,G,V=band(a,vk,lam)
    print("%.0e %.5f %.5f  surplus %.6f, lam %.6f, 1-(3/2)V/V0 = %.6f"%(kk,B**3/(3*vk*V0),V/(k*V0**2)**(1/3),G,lam,1-1.5*V/V0))
# (2) shape f=cos^2-type on [-1,1]: x=-f'/f, lam=1, a=0; exact filter on a grid driven by one simulated flow
import sys
if len(sys.argv)>1: sys.exit()
rng=np.random.default_rng(3); L=1.; f=lambda e:np.where(abs(e)<L,np.cos(np.pi*e/2/L)**2,0.)/L; x=lambda e:np.pi/L*np.tan(np.clip(np.pi*e/2/L,-1.54,1.54))
dt=2e-6;n=100000; 
dv=2e-3; v=np.arange(-6,6,dv); D=.5/dv**2; pi=f(v); pi/=pi.sum()*dv; mu=.3;p=0.
for i in range(n):
    dQ=x(mu-p)*dt+dt**.5*rng.standard_normal(); xx=np.where(pi>1e-12,x(v-p),0); 
    pi=pi*np.exp(xx*dQ-.5*xx**2*dt); 
    if i%1==0: pi[1:-1]+=dt*D*(pi[2:]-2*pi[1:-1]+pi[:-2])
    pi/=pi.sum()*dv; mu+=dt**.5*rng.standard_normal(); p+=dQ
m=(pi*v).sum()*dv; print("filter after t=%.2f: |mean-p|=%.4f, L1 distance of the posterior shape from f = %.4f, V %.4f vs %.4f"%(n*dt,abs(m-p),abs(pi-f(v-p)).sum()*dv,(pi*(v-m)**2).sum()*dv,(f(v)*v*v).sum()*dv))
# (3)
def low(G2,R,nD2): return brentq(lambda V:4*R*V*np.log(1+nD2/V)-G2,1e-12,10)
print("entropy bound, V0=1,a=1: two states, k->0: V>=%.4f (exact .3855); three states with surplus .99: V>=%.4f"%(low(.92414**2,.5,8),low(.99**2,1.,24)))
for N in (4,8,16,64,256): print("binomial chain N=%d d^2=%.3f lower bound with surplus sqrt(2): %.5f"%(N,4/N,low(2.,N/2,(N+1)*4*N)))
