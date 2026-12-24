# Floor of the root mean square error, in units of the stationary standard deviation.
# News: a=1, continuous part Sigma_c, jumps +-1 at total rate lam. U(Z)=int phi(Phi^{-1}(F(z)))dz.
# Floating point; characteristic function inverted by FFT. Not a proof.
import numpy as np
from scipy.special import ndtri
a=1.0
def U(tau,Sc,lam,n=2**15):
    s2=Sc*(1-np.exp(-2*a*tau))/(2*a); W=8+10*np.sqrt(s2+lam*(1-np.exp(-2*a*tau))/(2*a))
    dz=2*W/n; z=-W+dz*np.arange(n); w=2*np.pi*np.fft.fftfreq(n,dz)
    gx,gw=np.polynomial.legendre.leggauss(40); s=tau*(gx+1)/2; gw=gw*tau/2
    psi=lam*(np.cos(np.outer(w,np.exp(-a*s)))-1)@gw
    cf=np.exp(-s2*w*w/2+psi)
    f=np.real(np.fft.fft(cf*np.exp(1j*w*W)))/(n*dz)
    f=np.clip(f,1e-300,None); lo=np.cumsum(f)*dz-f*dz/2; hi=np.cumsum(f[::-1])[::-1]*dz-f*dz/2
    t=np.minimum(lo,hi); t=np.clip(t,1e-14,.5); x=ndtri(t)
    v=np.exp(-x*x/2)/np.sqrt(2*np.pi); v[t<=2e-14]=0
    return v.sum()*dz
taus=np.geomspace(.004,3,60)
for Sc,lam in ((1,0),(1,1),(.5,1),(.2,1),(.2,.3),(.05,1)):
    u=np.array([U(t,Sc,lam) for t in taus])
    low=u*(1-np.exp(-a*taus))/(a*taus**1.5); L=max(low.max(),Sc**.5)
    g=(np.exp(2*a*taus)-1)/(2*a); F=np.exp(a*taus)*(taus*L/np.sqrt(g)-u)
    sd=np.sqrt((Sc+lam)/(2*a)); i=F.argmax()
    print('Sc %.2f lam %.1f  L/sqrt(Sc) %.4f at tau %.3f ; floor/sd %.4f at tau %.3f'%(Sc,lam,L/Sc**.5,taus[low.argmax()],max(F[i],0)/sd,taus[i]))
