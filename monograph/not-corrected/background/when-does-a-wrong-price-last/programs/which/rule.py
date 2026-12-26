"""Chance in the figures: growth of belief b0+beta*e, times (1-B), minus 1, plus z; z a Brownian motion with step s. a=v=1, fixed units, ample money (or at most X units).
e=phi(B,z): E de = y(e-e0)dt while people stake, phi<=B, phi>=B-X. Marched to rest from above (all expect rest) and from below (all expect the end).
Printed: do both agree; the z at which phi jumps, read at three B, against the equal-area rule."""
import numpy as np
def field(b0,beta,e0,y,s,X=9.,nB=240,nz=231,zr=(-.9,1.0),T=None,up=True):
    B=np.linspace(0,1,nB+1)[:,None]; z=np.linspace(*zr,nz)[None,:]; dB=1/nB; dz=(zr[1]-zr[0])/(nz-1)
    hi=np.minimum(B,e0)*np.ones_like(z); p=np.maximum(hi,B-X) if up else np.maximum(0*hi,B-X)
    G=(b0+beta*np.linspace(0,1,2)).max(); dt=.8/(.6*G/dB*.6+s*s/dz**2+y); T=T or 5/y
    for i in range(int(T/dt)):
        g=B*((b0+beta*np.clip(p,0,1))*(1-B)-1+z); f=np.empty_like(p);b=np.empty_like(p); f[:-1]=(p[1:]-p[:-1])/dB;f[-1]=0;b[1:]=f[:-1];b[0]=0
        Z=np.empty_like(p); Z[:,1:-1]=p[:,2:]-2*p[:,1:-1]+p[:,:-2]; Z[:,0]=p[:,1]-p[:,0]; Z[:,-1]=p[:,-2]-p[:,-1]
        p=p+dt*(np.where(g>0,g*f,g*b)+.5*s*s/dz**2*Z-y*(p-e0)); p=np.maximum(np.minimum(p,np.minimum(B,e0)),B-X)
    return B[:,0],z[0],p
def Gam(b0,beta,e0,y,z,Bs,dt=.004):
    """error today on the ending path, at the shares Bs (no chance): backwards from the touch. e=B where nobody stakes."""
    a=1-z; g=np.linspace(1e-6,e0,20001); H=g*(a-(b0+beta*g)*(1-g))-y*(e0-g); i=np.flatnonzero((H[:-1]<0)&(H[1:]>=0))
    if len(i)==0: return None
    e=B=g[i[0]]; P=[(B,e)]; f=lambda B,e:(B*((b0+beta*e)*(1-B)-a),y*(e-e0))
    for _ in range(int(60/y/dt)):
        u=f(B,e);w=f(B-dt/2*u[0],e-dt/2*u[1]);B-=dt*w[0];e-=dt*w[1]
        if B<=P[-1][0] or B>.97: break
        P.append((B,e))
    P=np.array(P); return np.where(Bs<=P[0,0],Bs,np.where(Bs<=P[-1,0],np.interp(Bs,P[:,0],P[:,1]),np.nan))
def rule(b0,beta,e0,y,X=9.):
    """smallest z at which the area is >=0 for some B: Z0"""
    Bs=np.linspace(.01,.95,400); lo,hi=-.9,1.
    def ok(z):
        G=Gam(b0,beta,e0,y,z,Bs)
        if G is None: return True
        G=np.maximum(G,Bs-X); h=np.minimum(Bs,e0); A=(h-G)*((b0+beta*(h+G)/2)*(1-Bs)-1+z); v=(h-G>1e-3)&(h>G); return np.any(A[v]>=0) or np.any(np.isnan(G)&(Bs<.6)&False)
    for _ in range(22):
        m=(lo+hi)/2
        if ok(m): hi=m
        else: lo=m
    return hi
