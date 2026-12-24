"""Spot checks (floating point) of the kernel lemma, the ramp and the bound for the best reply. x = a*tau."""
import numpy as np
from gain import fam,ph,best
e=np.unique(np.concatenate([np.linspace(0,6,401),np.geomspace(6,1e6,120)]))
GL=np.polynomial.legendre.leggauss(300)
tr=lambda F,x:np.sum(.5*(F[1:]+F[:-1])*np.diff(x)[:,None],0)
def hker(e,rho,dl,b,j):  # P_tau h_b (j=0), h_b' (1), d/de P h_b' (2) from (a): M*phi_omega at rho e
    om=1-rho**2+dl**2/(1-dl**2); bp=b/(1-dl**2); q=1-dl**2
    y=rho*e; c=(2*np.pi*q)**.5/(2*b)
    if j==0:
        n,wt=GL; z=bp*n; return (np.exp(-(y[:,None]-z)**2/(2*om)+q*z*z/2)@wt)*bp*c/(2*np.pi*om)**.5
    f=lambda x:np.exp(-x*x/(2*om))/(2*np.pi*om)**.5
    Mb=c*np.exp(q*bp*bp/2); a1=Mb*(f(y+bp)-f(y-bp))   # d/dy P0
    if j==1: return a1
    return rho*Mb*(-(y+bp)*f(y+bp)+(y-bp)*f(y-bp))/om
print("delta | (a) max err of formula vs Mehler | (c) sup a*int/log(1/d) | (d) sup ratio | (e) sup a*int | (b) sup |Ph-1|/(rho^2(1+e^2))")
for dl in (.35,.1,.03):
    b=(3*(1-dl**2))**.5; x=np.concatenate([[0],np.geomspace(1e-3*dl**2,22,1200)]); R=np.exp(-x)
    ee=e[e<5]; err=max(abs(hker(ee,r,dl,b,0)-fam(ee,r,1-(1-dl**2)*r*r,b)[0]/ph(ee)).max() for r in (1.,.9,.5,.1))
    P0=np.array([hker(e,r,dl,b,0) for r in R]); P1=np.array([hker(e,r,dl,b,1)/1 for r in R]); P2=np.array([hker(e,r,dl,b,2) for r in R])
    bp=b/(1-dl**2); l=np.log(1/dl)
    # P_tau(h_b') = derivative in y of M*phi (a1)
    c=tr(P1**2,x).max()/l; d=(tr(P2**2,x)/(l+1/(dl**2+(e-bp)**2)+1/(dl**2+(e+bp)**2))).max(); E=tr(np.maximum(P0-1,0),x).max()
    sel=x<8; bb=(abs(P0-1)[sel]/(R[sel,None]**2*(1+e*e))).max()
    # ramp: 1+(1-sg)[c h_b - int P h_b dc], rate k0*sg per unit of x
    out=[]
    for sg in (.1,.02):
        for k0 in (.05,):
            s=np.geomspace(1e-3,1/(k0*sg),60); mn=9
            for t in s:
                sl=x<=t; mn=min(mn,(1+(1-sg)*(k0*sg*t*P0[0]-k0*sg*(tr(P0[sl],x[sl])+max(t-x[sl][-1],0)*P0[sl][-1])))[:].min()/sg)
            out.append(mn)
    print("%.2f | %.1e | %.3f | %.3f | %.3f | %.2f | ramp min h/varsigma, k0=.05: %s"%(dl,err,c,d,E,bb,np.round(out,3)),flush=True)
for u in (.1,.03,.01,1e-3): L=(1-u)**.5; print("u %.0e: (best reply -1+1.5u)/u^2 = %.3f"%(u,(best(u/2,3**.5*u*L,L)[0]-1+1.5*u)/u**2))
