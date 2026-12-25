"""Entry after seeing the gap. q'=z tanh q - k, E'(f)=m sinh q (capped at 1), z=f/sqrt(phi),
k=2 sqrt(gamma chi/nu), m=w/sqrt(2 nu phi). Correctors in only where E'<1."""
import numpy as np, mpmath as mp
from math import *
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.stats import norm
def curve(k,Z=None):
    Z=Z or max(30.,6*k)
    s=solve_ivp(lambda t,q:-( (Z-t)*np.tanh(q)-k),(0,Z),[atanh(k/Z)],rtol=1e-9,atol=1e-11,dense_output=True)
    return lambda z:s.sol(Z-np.asarray(z))[0]
def eq(k,m,zz=np.linspace(0,8,8001)):
    q=curve(k)(zz);p=np.where(q>asinh(1/m),1.,m*np.sinh(np.minimum(q,600)))
    zs=zz[p>=1].max() if (p>=1).any() else 0.
    E=np.concatenate([[0],np.cumsum((p[1:]+p[:-1])/2)*(zz[1]-zz[0])])
    rms=sqrt(np.trapezoid(E**2*2*norm.pdf(zz),zz)); return zs,rms,E
if __name__=='__main__':
    print('band edge z*, error left / typical mistake; rows k, columns m=w/sqrt(2 nu phi) = 3 1 .3 .1 .01 .001')
    for k in (.5,1,1.5,2,3): print(k,[(round(a,2),round(b,3)) for a,b,_ in (eq(k,m) for m in (3,1,.3,.1,.01,.001))])
    print('m below which correctors never leave, 1/sinh q(0):',[(k,'%.3g'%(1/sinh(float(curve(k)(0))))) for k in (.5,1,1.5,2,3)])
    print('typical error in units w/sqrt(2nu) when they never leave:',[(k,round(eq(k,1e-6)[1]/1e-6,2)) for k in (.5,1,1.5,2,3)])
    print('cases, gamma=3: nu,w,typical mistake; bill -> edge of band %, error left %, time present %, own stake')
    for nu,w,P in ((.1,.16,.3),(.1,.16,1.),(.23,.16,.3),(1,.25,.3),(.2,.25,.5),(.2,.05,.3),(.2,.05,.1),(1,.05,.1)):
        r=[]
        for x in (.01,.02,.034):
            zs,rm,_=eq(2*sqrt(3*x/nu),w/sqrt(2*nu)/P); r.append((round(100*zs*P,1),round(100*rm*P,1),round(200*norm.sf(zs))))
        print(nu,w,P,r)
    # growth G when a bill chi1 runs only while holding: parabolic cylinder matching, gamma=3
    def G(x1,g=3.):
        b=g-1;s=sqrt(g)
        def parts(G,K):
            a=-b*G/2;h=mp.hyp1f1(a,.5,K*K/2);dh=mp.diff(lambda z:mp.hyp1f1(a,.5,z*z/2),K);fin=dh/h
            pp=(.5+b*(x1+G))/s-.5;t=lambda z:z*g**(-.25)   # tau = g^{1/4} t, t=z/sqrt g
            lu=lambda z:mp.log(mp.pcfd(pp,t(z)))+z*z/(4*g)
            return fin,g*mp.diff(lu,K)
        def F(G,K):
            a,c=parts(G,K); return (a-c,(K/2-a)-mp.sqrt(g*x1))
        return F
    c=1/(2*(1+sqrt(3)))
    for m,g0,k0 in ((.5,.634,.674),(1,.397,1.03),(1.5,.244,1.33),(2,.148,1.61),(4,.0184,2.53)):
        r=mp.findroot(G(m*c),(g0*c,k0)); print('holding bill/ceiling',m,'G/ceiling',mp.nstr(r[0]/c,5),'comes in at',mp.nstr(r[1],5))
    # threshold for an outsider, w=0, nobody there: pays chi from now, trades after delay L, leaves on a chosen day
    def gain(z,H,L,g=3.):
        a=atanh(1/sqrt(g));u=H/sqrt(g);Y=sqrt(g)*tanh(u+a);I=.5*(g*log(cosh(u)+sinh(u)/sqrt(g))-H);U=(Y-1)/2
        v=1-exp(-2*L);return (.5*log(1+U*v)+.5*U*z*z*exp(-2*L)/(1+U*v)+I)/(g-1)
    print('smallest seen gap that brings an outsider in (typical sizes); bill/ceiling 1.05,2,4; delay nu L=0,.5,1,2')
    for m in (1.05,2,4):
        print(m,[round(brentq(lambda z:max(gain(z,H,L)-m*c*(H+L) for H in np.geomspace(1e-4,60,300)),0,300),2) for L in (0,.5,1,2)])
