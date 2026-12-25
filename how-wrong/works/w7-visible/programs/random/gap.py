"""Gap e=E(f) when the mistake is random: df=-nu f dt+s dB. Units: time 1/nu, f and E in sqrt(s^2/2nu).
m=w/s, k=2 sqrt(gamma chi/nu), a=nu K/(gamma A w^2). Careful correctors: gamma large, K/gamma and gamma chi fixed.
max( -E''+zE'+2E'G' - P , E-z )=0,  P=max(k sqrt(m^2+E'^2),(z-E)(1+E'^2/m^2)/a)
u=exp(-G): (-L+R)u=lam u,  R=max(0,(P^2/(m^2+E'^2)-k^2)/4) where in."""
import numpy as np
from scipy.linalg import solve_banded
from scipy.special import erfcx
from scipy.optimize import brentq
def cinf(a,m):
    if a>1e7: return 0.
    return brentq(lambda c:(1-c)*np.sqrt(1+c*c/m**2)-a*c,1e-12,1-1e-15)
def solve(m,k,a,h=.005,Z=9.,hedge=True,verbose=False):
    n=int(round(Z/h)); z=np.arange(n+1)*h; c=cinf(a,m)
    E=np.minimum(z,(z if a<1e7 else np.minimum(z,k*m*(1+np.log(np.maximum(z/(k*m),1))))) )*1.
    if a<1e7: E=np.minimum(z,c*z+k*m*np.log1p(z))
    Gp=np.zeros(n+1); lam=0.
    for out in range(400):
        for it in range(4000):
            v=np.gradient(E,h); 
            v[1:-1]=(E[2:]-E[:-2])/(2*h)
            S=np.sqrt(m*m+v*v); P1=k*S; P2=(z-E)*(1+v*v/m**2)/a
            sh=P2>P1
            Pv=np.where(sh,(z-E)*2*v/m**2/a,k*v/S); PE=np.where(sh,-(1+v*v/m**2)/a,0.); P=np.maximum(P1,P2)
            F=np.zeros(n+1); F[1:-1]=-(E[2:]-2*E[1:-1]+E[:-2])/h**2+(z*v+2*v*Gp-P)[1:-1]
            act=(F/ (2/h**2) + 0) < (E-z)   # E=z where obstacle residual larger
            lo=np.zeros(n+1);di=np.ones(n+1);up=np.zeros(n+1); rhs=z-E
            b=(z+2*Gp-Pv)/(2*h); I=~act; I[0]=I[-1]=False
            lo[I]=-1/h**2-b[I]; up[I]=-1/h**2+b[I]; di[I]=2/h**2-PE[I]; rhs[I]=-F[I]
            rhs[0]=0
            # end: E''=0 -> E' prescribed by outer law
            gN=c if a<1e7 else None
            if gN is None: # E' ~ slow manifold: zE'=k sqrt(m^2+E'^2)
                gN=k*m/np.sqrt(max(Z*Z-k*k,1e-9))
            di[-1]=1/h; lo[-1]=-1/h; rhs[-1]=gN-(E[-1]-E[-2])/h
            ab=np.zeros((3,n+1)); ab[0,1:]=up[:-1]; ab[1]=di; ab[2,:-1]=lo[1:]
            d=solve_banded((1,1),ab,rhs); 
            st=1. if it<30 else .5
            E=np.minimum(E+st*d,z)
            if np.max(abs(d))<1e-11: break
        else:
            if verbose: print('newton no conv',np.max(abs(d)))
        v=np.gradient(E,h); inn=E<z-1e-9
        P=np.maximum(k*np.sqrt(m*m+v*v),(z-E)*(1+v*v/m**2)/a)
        if not hedge or a>1e7: break
        R=np.where(inn,np.maximum(0,(P**2/(m*m+v*v)-k*k)/4),0.)
        rho=(1-c)**2*(m*m+c*c)/(4*a*a*m**4); g=(-1+np.sqrt(1+4*rho))/2
        u=np.exp(-g*z*z/2)
        lo=-1/h**2-z/(2*h); up=-1/h**2+z/(2*h); di=2/h**2+R
        up[0]=-2/h**2; lo[0]=0
        lo[-1]=-1/h+0; di[-1]=1/h+g*(Z-h/2); up[-1]=0   # u'=-gZ u
        ab=np.zeros((3,n+1)); ab[0,1:]=up[:-1]; ab[1]=di; ab[2,:-1]=lo[1:]
        for j in range(60):
            r=u.copy(); r[-1]=0; un=solve_banded((1,1),ab,r); lam=u[0]/un[0]; un/=un[0]
            if np.max(abs(un-u))<1e-13: break
            u=un
        G=-np.log(np.maximum(u,1e-300)); new=np.gradient(G,h); new[0]=0; new[-1]=g*Z
        ch=np.max(abs(new-Gp)[z<Z-1]); Gp=.5*Gp+.5*new
        if ch<1e-7: break
    else: print('outer no conv',ch)
    mu=P-2*v*Gp; mu=np.where(inn,mu,z)
    return dict(z=z,E=E,v=v,P=P,mu=mu,Gp=Gp,lam=lam,inn=inn,h=h,m=m,k=k,a=a)
def mean(z,y): 
    w=np.exp(-z*z/2); t=y*w; return np.trapezoid(t,z)*np.sqrt(2/np.pi)
def beta(s): return mean(s['z'],s['v']**2)/mean(s['z'],s['E']**2)
def edge(s): return s['z'][np.argmax(s['inn'])] if s['inn'][1:].any() else np.inf
def border(s):
    q=(s['z']-s['E'])*np.sqrt(1+s['v']**2/s['m']**2)-s['a']*s['k']*s['m']; i=np.argmax(q>0)
    return s['z'][i-1]+s['h']*(-q[i-1])/(q[i]-q[i-1]) if (q>0).any() else np.inf
def M(y): return np.sqrt(np.pi/2)*erfcx(y/np.sqrt(2))
def T(z0,z1): 
    y=np.linspace(z1,z0,2001); return np.trapezoid(M(y),y)
def inv(s,e): return np.interp(e,s['E'],s['z'])
def half(s,z0): return T(z0,inv(s,np.interp(z0,s['z'],s['E'])/2))
def rate(s,z0): return np.interp(z0,s['z'],s['mu']/np.maximum(s['E'],1e-12))
def meanhalf(s,z0):   # time at which the expected gap is half
    x,wt=np.polynomial.hermite_e.hermegauss(80); wt=wt/wt.sum(); e0=np.interp(z0,s['z'],s['E'])
    f=lambda t:(lambda y:np.sum(wt*np.sign(y)*np.interp(abs(y),s['z'],s['E'])))(z0*np.exp(-t)+np.sqrt(1-np.exp(-2*t))*x)-e0/2
    return brentq(f,1e-4,8)
