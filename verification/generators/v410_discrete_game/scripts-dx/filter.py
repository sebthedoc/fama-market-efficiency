"""Independent check: exact grid filter for (mu | flow) under the feedback x_t(e) of gain.py, true mu simulated; compare posterior with f_t and mean with the linear price."""
import numpy as np
from gain import fam,ph
rng=np.random.default_rng(int(__import__('sys').argv[1])); u=.1; al=u/2; lam=(1-u)**.5; dl=.35; b=(3*(1-dl**2))**.5; sg=.5
h=.02; e=np.arange(-7,7+h/2,h); g=ph(e); dt=4e-5; T=1.2; n=int(T/dt)
f,f1,f2=fam(e,1.,dl**2,b); fb=(1-sg)*f+sg*g; S=-((1-sg)*al/lam)*(f1+e*f)
# f_t on the grid by its linear equation df=[L f+lam S']dt+S dQ (cross-checked with the closed form), posterior by splitting in v
ft=fb.copy(); Sp=np.gradient(S,h); v=np.arange(-9,9+h/2,h); pi=np.interp(v,e,fb,0,0); pi/=pi.sum()*h; mu=rng.choice(e,p=fb/fb.sum()); p=0.; Qs=[]
def D(F,c): # al*(s2 F''+(eF)')
    G=np.zeros(len(F)+1); G[1:-1]=c[0]*(F[1:]-F[:-1])/h+al*.5*(c[1][1:]*F[1:]+c[1][:-1]*F[:-1]); return (G[1:]-G[:-1])/h
for i in range(n):
    x=(S-lam*np.gradient(ft,h))/ft; xm=np.interp(mu-p,e,x); dQ=xm*dt+dt**.5*rng.standard_normal(); xv=np.interp(v-p,e,x)
    pi*=np.exp(xv*dQ-.5*xv**2*dt); pi+=dt*D(pi,(.5,v)); pi/=pi.sum()*h
    ft=ft+dt*(D(ft,(al,e))+lam*Sp)+S*dQ; mu+=-al*mu*dt+dt**.5*rng.standard_normal(); p+=-al*p*dt+lam*dQ; Qs.append(dQ)
m=(pi*v).sum()*h; ff=np.interp(v-p,e,ft); tau=(np.arange(n)[::-1]+.5)*dt; cf=fb.copy()
for k in range(0,n,50): r=np.exp(-al*tau[k]); vv=1-(1-dl**2)*r*r; a,a1,_=fam(e,r,vv,b); cf+=-((1-sg)*al/lam)*(a1+e*a)/r*sum(Qs[k:k+50])
print("posterior mean - linear price %.1e (price moved %.2f); L1(posterior, f_t) %.1e; L1(f_t, closed form) %.1e; L1(f_t, fbar) %.1e; min f_t/g %.3f"%(m-p,p,abs(pi-ff).sum()*h,abs(ft-cf).sum()*h,abs(ft-fb).sum()*h,(ft/g)[abs(e)<5].min()))
