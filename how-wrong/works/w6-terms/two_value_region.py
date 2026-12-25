"""Two states +-1, a=sigma=1. Lambda(V,m): least information rate (nats per unit time) at error V and pay m, one asset.
Lagrangian: maximise lam*m - info + nu*(1-V). Score G on the price p=tanh z: gam = lam^2/(2G'') + pG' - p artanh p + nu p^2.
Upper bound: the triple (V,m,info) of the rule c=lam/G'' played directly (exact law). Lower bound: lam*m+nu*(1-V)-gam,
valid for any number of assets. Both on a grid, floating point."""
import numpy as np, sys
from scipy.optimize import least_squares
N=6000; Z=np.linspace(0,9,N+1); h=Z[1]; zz=np.linspace(0,9,2*N+1); P=np.tanh(zz).tolist(); S=(1/np.cosh(zz)**2).tolist(); Q=(np.tanh(zz)*zz).tolist()
def shoot(lam,nu,gam,keep=False):
    g=0.; k=lam*lam/2; D=[]
    for i in range(N):
        j=2*i; d=gam-P[j]*g+Q[j]-nu*P[j]**2
        if d<=1e-12: return (False,D)
        if keep: D.append(d)
        gm=g+h/2*S[j]*k/d; d2=gam-P[j+1]*gm+Q[j+1]-nu*P[j+1]**2
        if d2<=1e-12: return (False,D)
        g+=h*S[j+1]*k/d2
        if g>1e6: return (False,D)
    if keep: D.append(gam-P[-1]*g+Q[-1]-nu*P[-1]**2)
    return True,D
def solve(lam,nu):
    lo,hi=0.,4+lam+abs(nu)
    for _ in range(44):
        m=(lo+hi)/2
        if shoot(lam,nu,m)[0]: hi=m
        else: lo=m
    D=np.array(shoot(lam,nu,hi,True)[1]); p=np.tanh(Z); s=1/np.cosh(Z)**2; c=2*D/lam
    T=lambda f:np.sum((f[1:]+f[:-1])/2)*h
    I=2*p*s/c**2; J=np.exp(-np.r_[0,np.cumsum((I[1:]+I[:-1])/2)*h]); d=2*J/c**2*s; n=T(d)
    V=1-T(p*p*d)/n; m=T(c*d)/n; info=T(J)/n
    return V,m,info,lam*m+nu*(1-V)-hi,hi
def at(V,m):
    f=lambda u:(lambda r:[r[0]-V,r[1]-m])(solve(np.exp(u[0]),u[1]))
    b=None
    for u0 in ([.5,1.],[0.,0.],[1.,3.],[1.6,6.]):
        r=least_squares(f,u0,xtol=1e-9,ftol=1e-12,diff_step=1e-4,max_nfev=14)
        if b is None or r.cost<b.cost: b=r
        if b.cost<1e-11: break
    return np.exp(b.x[0]),b.x[1],solve(np.exp(b.x[0]),b.x[1])
if __name__=='__main__':
    V,m=map(float,sys.argv[1:]); l,nu,r=at(V,m); q=np.sqrt(1-V); R=q*np.arctanh(q)
    print(f"V {r[0]:.4f} m {r[1]:.4f} | lam {l:.4f} nu {nu:.4f} gam {r[4]:.5f} | Lambda upper {r[2]:.5f} lower {r[3]:.5f} | R(V) {R:.5f}  m^2/2V {m*m/2/V:.5f} | excess over the larger {r[2]/max(R,m*m/2/V)-1:+.3%}")
