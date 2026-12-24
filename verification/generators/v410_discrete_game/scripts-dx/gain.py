"""Profile with exactly linear Bayesian price. Units: Sigma=sigma_z=1, error variance s^2=1; al=a s^2=u/2, lam^2=1-u, vk=2 sqrt3 al lam (B^2=3).
f_t = fbar + int psi_{t-r} dQ_r, psi_tau = e^{tau L} Sbar, L=al(d^2+d e), fbar=(1-sg) f_b + sg g. Gain = best reply (exact smooth-fit band) - profile."""
import numpy as np, sys
from scipy.special import ndtr
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
ph=lambda z:np.exp(-z*z/2)/np.sqrt(2*np.pi)
def fam(e,rho,v,b):   # f_b^tau and two derivatives
    r=v**.5; A=(e+rho*b)/r;B=(e-rho*b)/r;c=1/(2*rho*b)
    f=np.where(e>0,ndtr(-B)-ndtr(-A),ndtr(A)-ndtr(B))*c
    return f,(ph(A)-ph(B))*c/r,(-A*ph(A)+B*ph(B))*c/v
def best(a,vk,lam):
    s2=.5*(1+lam**2)
    def f(B):
        r=solve_ivp(lambda e,y:[(1+a*e*y[0])/s2],[0,B],[0],rtol=1e-11,atol=1e-13);u=r.y[0,-1];du=(1+a*B*u)/s2;G=1/(lam*du);return lam*G*u-(B-vk),G
    B=brentq(lambda B:f(B)[0],1.,2.6); return f(B)[1],B
def prof(u,dl,m):
    al=u/2;lam=(1-u)**.5;vk=2*3**.5*al*lam;b=(3*(1-dl**2))**.5; d=np.concatenate([np.linspace(0,b-8*dl,400)[:-1] if b>8*dl else [0.],np.linspace(max(0,b-8*dl),b+8*dl,1201),np.linspace(b+8*dl,8,300)[1:]]); e=d
    g=ph(e); x=np.concatenate([[0],np.geomspace(1e-3*dl**2,12,1500)]) # x=al*tau
    P=np.zeros((len(x),len(e)));P1=P.copy()
    for i,xx in enumerate(x):
        rho=np.exp(-xx);v=1-(1-dl**2)*rho**2;f,f1,f2=fam(e,rho,v,b);P[i]=(f1+e*f)*np.exp(xx);P1[i]=(f2+f+e*f1)*np.exp(xx)
    P[x>4]*=0;P1[x>4]*=0  # tail e^{-3x}: negligible, avoids cancellation
    I=lambda F:np.sum(.5*(F[1:]**2+F[:-1]**2)*np.diff(x)[:,None],0)*al/lam**2
    sd=I(P)**.5; sd1=I(P1)**.5; sg=0.
    with np.errstate(all='ignore'): rat=np.nanmax(np.where(e<6,sd/g,0))
    f,f1,f2=fam(e,1.,dl**2,b)
    sg=m*rat/(1+m*rat)     # weight sg so that sg*g = m standard deviations everywhere
    q=1-sg; mean=-(q*al/lam)*(f1+e*f)-lam*(q*f1-sg*e*g); s=lam*q*sd1
    from scipy.special import erf
    Eabs=np.where(s>0,s*(2/np.pi)**.5*np.exp(-np.minimum(mean**2/(2*np.maximum(s,1e-300)**2),700))+mean*erf(mean/(np.maximum(s,1e-300)*2**.5)),abs(mean))
    Ex=2*np.trapezoid(Eabs,e); G,B=best(al,vk,lam); pay=lam-vk*Ex
    return G,pay,B,sg,Ex*3**.5
if __name__=="__main__":
  print("u  | best reply | profile | gain/u | gain/u^1.5 | delta, sigma (weight), max sd ratio m")
  for u in (.1,.03,.01,1e-3,1e-4,1e-5,1e-6):
    for m in (4.,):
        r=min(((lambda R:(R[0]-R[1],dl,R))(prof(u,dl,m)) for dl in (.05,.08,.12,.18,.25,.35)),key=lambda z:z[0]); G,pay,B,sg,Ex=r[2]
        print("%.0e | %.8f | %.8f | %.4f | %.3f | %.2f %.4f B %.4f"%(u,G,pay,(G-pay)/u,(G-pay)/u**1.5,r[1],sg,B),flush=True)
