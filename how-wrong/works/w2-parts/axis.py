"""Tools on the frequency axis. The closed form is explicit there: with A=a^2+w^2 the cubic of the law has one negative root -r,
r^2(r+eta)=A(g-r), and the solution is E=(eta+r)/2+i*sqrt(A g/r-(eta+r)^2/4), 1/psi=r/(g-r). Units kappa=Sigma=sigma_z=1, T~=1/sqrt(theta)."""
import numpy as np
from scipy.signal import fftconvolve
h=.01; x=np.arange(-46,30,h); w=np.exp(x); PAD=4000
kr=1/np.sinh((np.arange(-PAD,PAD)+.5)*h)
def phase(l):
    """phase at the points w*exp(-h/2) of the outer function whose log modulus l is even in w (l linear in x at the right end)"""
    lp=np.concatenate([np.full(PAD,l[0]),l,l[-1]+(l[-1]-l[-2])*np.arange(1,PAD+1)])
    return -(fftconvolve(lp,kr,mode='same')*h/np.pi)[PAD:PAD+len(x)]
def mid(l): return np.concatenate([[l[0]],(l[1:]+l[:-1])/2])      # values at the same points
wm=w*np.exp(-h/2)
def market(m,y=None):
    """y=None: the limit of news that never reverts"""
    th=1-1/m
    if y is None: a=0.;eta=0.;g=1.
    else: a=2/((y+1)*np.sqrt(y-1)); eta=a*(3*y+1)/(2*np.sqrt(y)); g=a*np.sqrt(y)*(y-1)/2
    def at(w):
        A=a*a+w*w; lo=np.zeros_like(w); hi=np.full_like(w,g)
        for _ in range(110): c=(lo+hi)/2; up=c*c*(c+eta)>A*(g-c); hi=np.where(up,c,hi); lo=np.where(up,lo,c)
        r=hi; q=r*r*(r+eta)/A; return A,r,q                          # q=g-r without loss of digits
    A,r,q=at(w); l=.5*np.log1p(th*r/q); ph=phase(l)                  # b=exp(-l-i ph')
    Am,rm,qm=at(wm); lm=.5*np.log1p(th*rm/qm); b=np.exp(-lm-1j*ph)
    E=(eta+rm)/2+1j*np.sqrt(np.maximum(Am*g/rm-(eta+rm)**2/4,0)); G=E/(E+g)/np.sqrt(th)
    Ep=G/b                                                           # b=sqrt(Sigma)G/(sigma_z E_p)
    if a: v=eta/(eta+g); V0=1/(2*a); z=np.sqrt(th)*a/m; lam=np.sqrt(z*z+1-th*v)-z; V=V0*(1-lam**2)
    else: V0=V=np.inf; lam=1.
    return dict(m=m,th=th,a=a,g=g,eta=eta,b=b,l=lm,E=E,Ep=Ep,lam=lam,V=V,V0=V0,twok=np.sqrt(th)*lam/m,w=wm,W=wm*h/np.pi)
