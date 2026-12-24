"""Floating-point checks for orders without a rate (quadrature; no random numbers)."""
import numpy as np
from math import log, sqrt
from scipy.special import ndtr
bad=0
def chk(n,ok,i=''):
    global bad; bad+=0 if ok else 1; print('ok  ' if ok else 'FAIL',n,i)
ph=lambda u:np.exp(-u*u/2)/sqrt(2*np.pi)
u=np.linspace(-37,12,400001); P=ndtr(u); C=-(P*np.log(P)).sum()*(u[1]-u[0]); print('constant C',round(C,6))
# hidden order: explained part = entropy added by news (sigma_z=1)
X,W=np.polynomial.legendre.leggauss(80)
for S,L,d in((1,sqrt(3),.01),(1,sqrt(3),.3),(2,1,1.)):
    def f(t): s=sqrt(S*t); z=np.linspace(-L-12*s,L+12*s,200001); return z,s,(ndtr((z+L)/s)-ndtr((z-L)/s))/(2*L)
    J=0
    for x,w in zip(X,W):                       # tau=d*q^2 removes the root singularity
        q=(x+1)/2; z,s,g=f(d*q*q); g1=(ph((z+L)/s)-ph((z-L)/s))/(2*L*s); ok=g>1e-290
        J+=.5*S*(g1[ok]**2/g[ok]).sum()*(z[1]-z[0])*d*2*q*w/2
    z,s,g=f(d); g=g[g>0]; E=-(g*np.log(g)).sum()*(z[1]-z[0])-log(2*L); V=L*L/3
    chk(f'hidden order Sigma={S} L={L:.3f} delta={d}',abs(J-E)<1e-6,f'explained {J:.8f} entropy {E:.8f} C*sqrt {C*sqrt(S*d)/L:.8f}')
    chk('  news bound',E>=.5*log(1+S*d/V),f'{E:.5f} >= {.5*log(1+S*d/V):.5f}')
# short bursts: volume fixed at .1 per unit of time, tau=.05: error about N(0,1) value after a burst of length theta
m=np.linspace(-8,8,4001); w=ph(m); w/=w.sum(); th=2/np.pi*np.arctan(m); last=9; vol=.1*.05
for theta in(1e-4,1e-6,1e-8,1e-10):
    s=sqrt(theta)/vol; k=np.linspace(-1-8*s,1+8*s,6001); post=np.exp(-.5*((k[:,None]-th)/s)**2)/s*w; n=post.sum(1); a=(post@m); b=post@(m*m)
    ok=n>1e-280; ev=((b[ok]-a[ok]**2/n[ok])).sum()*(k[1]-k[0])/sqrt(2*np.pi)
    en=vol**2/theta*(w*th*th).sum()/.05
    chk(f'burst theta={theta:g}',ev<last,f'volume <= 0.1, error after burst {ev:.6f}, mean square rate {en:.3g}'); last=ev
chk('error becomes small at fixed volume',last<1e-3)
print('failures',bad)
raise SystemExit(1 if bad else 0)
