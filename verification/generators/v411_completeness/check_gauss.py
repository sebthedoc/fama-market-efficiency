"""Checks for Section N13, a=sigma=1, Sigma=2 (V0=1).  Floating point.
1. grid that nearly commutes with the news: largest relative error max (A kappa_i - (kappa L)_i)/kappa_i near the
   diagonal, and the size of what is left (absolute), for |u|<=U.
2. a rule that is not linear, order K(sign(mu-p)-mean): mean effort against 2 sigma^2 E h, h = Sigma/2 * relative Fisher
   information; the same for the smoothed belief (order y^tau); accounts of pi(mu)^2 and of one bounded score."""
import numpy as np
from math import erf
from scipy.special import ndtr
rng=np.random.default_rng(3); S=2.; V0=1.
print("1. commutator, tau=0.1, delta=0")
rho=np.exp(-.1); v=1-rho**2; sv=v**.5
for hh in (.08,.04,.02,.01):
    N=int(np.log(1/hh)*1.5/hh); x=np.arange(-N,N+1)*hh; u=np.linspace(-1.5,1.5,61)[:,None]
    e=np.r_[-np.inf,x[:-1]+hh/2,np.inf]; z=(e-rho*u)/sv; k=np.where(z[:,1:]<0,ndtr(z[:,1:])-ndtr(z[:,:-1]),ndtr(-z[:,:-1])-ndtr(-z[:,1:]))
    g=np.exp(-z**2/2)/np.sqrt(2*np.pi)/sv; ef=np.where(np.isfinite(e),e,0); fl=g*(-(ef-rho*u)/v)*S/2+ef*g      # flux at the cell ends
    Ak=np.diff(fl,axis=1); up=S/2/hh**2-x/2/hh; dn=S/2/hh**2+x/2/hh; up[-1]=0; dn[0]=0
    kL=-k*(up+dn); kL[:,1:]+=k[:,:-1]*up[:-1]; kL[:,:-1]+=k[:,1:]*dn[1:]
    d=Ak-kL; R=np.log(1/hh); near=np.abs(x-rho*u)<=min(R*sv,3.); print(f"   h={hh}: relative error {np.max(np.where(near,d/k,-9)):.4f}, rest {np.max(np.where(near,0,d)):.1e}, sum of errors {np.abs(d.sum(1)).max():.1e}")
print("2. sign rule")
n=241; m=np.linspace(-6,6,n); dx=m[1]-m[0]; ga=np.exp(-m*m/2); ga/=ga.sum()
def P(t): r=np.exp(-t); K=np.exp(-(m[None]-r*m[:,None])**2/2/(1-r*r)); return K/K.sum(1)[:,None]
def h2(p): lu=np.log(np.maximum(p,1e-300)/ga); d=np.gradient(lu,dx,axis=1); return (S/2*d*d*p).sum(1)
f=np.tanh(m); Af=S/2*np.gradient(np.gradient(f,dx),dx)-m*np.gradient(f,dx); Pt=P(.1)
for dt in (.02,.01,.005):
    M=300; T=20.; K=1.5; pi=np.tile(ga,(M,1)); G=P(dt); acc=np.zeros(8); c0=0
    for i in range(int(T/dt)):
        p=pi@m; y=K*np.tanh((m[None]-p[:,None])/.15); y-= (pi*y).sum(1)[:,None]
        if i*dt>4:
            c=(pi*y)@m; bt=(pi*y)@Pt; pt=pi@Pt
            acc+=[(pi*y*y).sum(1).mean(),2*h2(pi).mean(),(bt*bt/pt).sum(1).mean(),2*h2(pt).mean(),(c*c).mean(),2*(p*p).mean(),(((pi*y)@f)**2).mean(),-2*((pi@f)*(pi@Af)).mean()]; c0+=1
        dI=np.sqrt(dt)*rng.normal(size=(M,1)); pi=pi*np.exp(y*dI-y*y*dt/2); pi/=pi.sum(1)[:,None]; pi=pi@G      # innovation: centred order
    a=acc/c0; print(f"   dt={dt}: effort {a[0]:.4f} vs 2h {a[1]:.4f} | smoothed {a[2]:.4f} vs {a[3]:.4f} | E c^2 {a[4]:.4f} vs 2a E p^2 {a[5]:.4f} | tanh score {a[6]:.4f} vs {a[7]:.4f}",flush=True)
