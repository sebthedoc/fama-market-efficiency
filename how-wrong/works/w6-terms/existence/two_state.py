"""Symmetric stationary Markov equilibrium of N equal traders, value +-1 with switching rate q each way, sigma=1,
effort x^2/(2T), Ttot=N*T.  l = log odds, p=tanh(l/2).  Unknown v_+(l), v_-(l)=v_+(-l), gamma.  Newton + continuation."""
import numpy as np, sys
from scipy.sparse import lil_matrix, csc_matrix
from scipy.sparse.linalg import splu
q=0.5
def parts(v,l,h,N,T):
    p=np.tanh(l/2); vm=v[::-1]
    d=np.gradient(v,h,edge_order=2); dd=np.empty_like(v); dd[1:-1]=(v[2:]-2*v[1:-1]+v[:-2])/h**2; dd[0]=dd[1]; dd[-1]=dd[-2]
    dm=-d[::-1]
    A=2*N*T/(1-N*T*(d-dm))
    xp=T*(1-p+A*d); xm=T*(-1-p+A*dm)
    return p,vm,d,dd,dm,A,xp,xm
def res(z,l,h,N,T):
    v,g=z[:-1],z[-1]; p,vm,d,dd,dm,A,xp,xm=parts(v,l,h,N,T)
    r=xp*(1-p)-xp**2/(2*T)+(A*N*(xp-xm)/2-2*q*np.sinh(l))*d+.5*A**2*dd+q*(vm-v)-g
    r=r/(1+2*q*np.cosh(l)+A**2)
    return np.append(r,v[len(v)//2])
def solve(N,Tt,n=801,z0=None,l0=None):
    T=Tt/N; L=np.arcsinh((3+4*Tt**2)/q*2)+1; l=np.linspace(-L,L,n); h=l[1]-l[0]
    z=np.zeros(n+1) if z0 is None else np.append(np.interp(l,l0,z0[:-1]),z0[-1])
    m=n+1
    # colouring: v_j affects rows j-2..j+2 and mirrored (and the ends)
    for it in range(80):
        r=res(z,l,h,N,T); nr=np.abs(r).max()
        if nr<1e-10: break
        J=np.empty((m,m)); 
        for j in range(m):
            e=1e-7*max(1e-3,abs(z[j])); zz=z.copy(); zz[j]+=e; J[:,j]=(res(zz,l,h,N,T)-r)/e
        dz=np.linalg.solve(J,-r); s=1.
        while s>1e-4:
            rn=res(z+s*dz,l,h,N,T)
            _,_,d,_,dm,A,_,_=parts((z+s*dz)[:-1],l,h,N,T)
            if A.min()>0 and np.linalg.norm(rn)<np.linalg.norm(r)*(1-.1*s): break
            s/=2
        z=z+s*dz
    ok=nr<1e-7
    p,vm,d,dd,dm,A,xp,xm=parts(z[:-1],l,h,N,T)
    return z,l,ok,nr,stats(l,h,p,A,xp,xm,N,T)
def stats(l,h,p,A,xp,xm,N,T):
    f=(p*A**2-4*q*np.sinh(l))/A**2; I=np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2*h)]); w=np.exp(I-I.max()+0)/A**2
    w/=w.sum(); a,b=(1+p)/2,(1-p)/2
    V=(w*(1-p**2)).sum(); G=(w*(1-p**2)*A/2).sum()
    eff=N*(w*(a*xp**2+b*xm**2)).sum()/(2*T); rev=N*(w*(a*xp*(1-p)-b*xm*(1+p))).sum()
    bmin=min((xp/(T*(1-p)))[len(p)//8:-len(p)//8].min(),0+1e9)
    return dict(V=V,EG=G,rev=rev,pay=rev-eff,share=eff/rev,bmin=bmin,bmax=(xp/(T*(1-p))).max())
def take(Tt):
    e=2*q/Tt**2; L=np.arcsinh((3+4*Tt**2)/q*2)+3; l=np.linspace(-L,L,200001); p=np.tanh(l/2); om=1/np.cosh(l/2)**2
    w=np.exp(-e/om+e)/om; V=(w*om).sum()/w.sum(); return V,Tt*V/2
if __name__=='__main__':
    n=int(sys.argv[2]) if len(sys.argv)>2 else 601
    N=int(sys.argv[1]); z=l=None
    for Tt in [.3,1,2,4,7,10,16,25,40,63,100,160,250,400,630,1000]:
        z,l,ok,nr,s=solve(N,Tt,n,z,l); t=take(Tt)
        print(N,Tt,ok,'%.1e'%nr,'g*N=%.5f'%(z[-1]*N),' '.join('%s=%.5f'%kv for kv in s.items()),'take V=%.5f pay=%.5f'%t,flush=True)
        if not ok: break
