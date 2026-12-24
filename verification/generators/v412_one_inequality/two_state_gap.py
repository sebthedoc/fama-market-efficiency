"""Two states (values +-1, a=sigma=1), quadratic cost x^2/(2T), commitment. Exact worth U_T(V) from the equation of
cm:thm:quad against the bound c(V)-R(V)/T, c(V)=U_inf(V), R(V)=r artanh r, r=sqrt(1-V).  Floating point.
Each solution is checked by strong duality: dual value against the value of its law; rows that miss by 5e-4 are dropped."""
import numpy as np
from scipy.interpolate import CubicHermiteSpline
N=24000; u=np.linspace(1,2e-4,N); Y=1-u**2; Y[0]=0.; Ym=(Y[1:]+Y[:-1])/2; dY=np.diff(Y)
pot=lambda y:y*np.arctanh(y)
PY,PM=pot(Y),pot(Ym)
def shoot(G,om,th):
    """D=1/(2G''), all problems at once; first index at which D<=0 (N if never)"""
    g=np.zeros_like(G); dead=np.full(G.shape,N); D=np.empty((N,)+G.shape); al=np.ones(G.shape,bool)
    for i in range(N):
        d=G-om*Y[i]**2-Y[i]*g+th*PY[i]; al&=d>1e-9; dead=np.where((dead==N)&~al,i,dead); D[i]=np.where(al,d,1.)
        if i==N-1: break
        h=dY[i]; d2=G-om*Ym[i]**2-Ym[i]*(g+h/4/D[i])+th*PM[i]; al&=d2>1e-9; dead=np.where((dead==N)&~al,i+1,dead)
        g=np.where(al,g+h*.5/np.where(al,d2,1.),g)
    return dead,D
t=lambda F:np.sum((F[1:]+F[:-1])/2*dY)
def law(D,n,th):
    D=D.copy()
    if n<N: D[n:]=D[n-1]*((1-Y[n:]**2)/(1-Y[n-1]**2) if th>0 else np.sqrt((1-Y[n:])/(1-Y[n-1])))
    c=2*D; I=2*Y/c**2; J=np.exp(-np.concatenate([[0],np.cumsum((I[1:]+I[:-1])/2*dY)])); lam=2*J/c**2
    Z=2*t(lam); lam/=Z; J/=Z
    return 1-2*t(Y**2*lam),2*t(c*lam),2*t(2*J/(1-Y**2))
if __name__=='__main__':
    P=[(o,th) for th,L in ((0.,[-3,-1.5,-.7,-.3,0,.25,.5,1,2,3,5,7,9,11]),(.25,[-3,-1.5,-.7,-.3,0,.5,1,2,3,5,8,14,22]),
       (1.,[-3,-1.5,-.7,-.3,0,.5,1,2,4,7,12,25,50]),(4.,[-3,-1,0,1,3,5,8,14,25,50,100,170])) for o in L]
    om,th=map(np.array,zip(*P)); lo=np.minimum(0,om)-1.; hi=np.maximum(om,0)+4+0*th
    for _ in range(46):
        m=(lo+hi)/2; dead,D=shoot(m,om,th); lo=np.where(dead<N,m,lo); hi=np.where(dead<N,hi,m)
    da,A=shoot(lo,om,th); db,B=shoot(hi,om,th); T={}; worst=0
    for k,(o,h) in enumerate(P):
        n=min(da[k],db[k]); b=np.nonzero(abs(A[:n,k]-B[:n,k])>1e-4*B[:n,k])[0]; n=b[0] if len(b) else n
        V,m,X=law(B[:,k],n,h); W=m-h*X/2; gap=hi[k]-o*(1-V)-W
        if abs(gap)<5e-4: T.setdefault(h,[]).append((V,W,o,m,X)); worst=max(worst,abs(gap))
        else: print('dropped: 1/T=%.2f omega=%g, misses by %.1e'%(h,o,gap))
    print('rows kept %d of %d, largest dual - primal %.1e'%(sum(map(len,T.values())),len(P),worst))
    def W(h,V):
        v,w,s=map(np.array,zip(*[r[:3] for r in sorted(T[h])])); return CubicHermiteSpline(v,w,s)(V) if v[0]<=V<=v[-1] else np.nan
    print('check against the table of Section N12, 1/T=1: V=.6229 %.5f (.28783)  V=.2336 %.5f (-.57778); free V=.1149 %.5f (.72073)'%(W(1.,.6229),W(1.,.2336),W(0.,.1149)))
    print('  V     c(V)    2R(V)  c^2/(2VR) | for 1/T = .25, 1, 4: exact worth, bound c-R/T, gap')
    for V in (.05,.1,.2,.3,.4,.5,.6,.7,.8,.9):
        r=np.sqrt(1-V); R=r*np.arctanh(r); c=float(W(0.,V)); s='%.2f  %.4f  %.4f  %.3f |'%(V,c,2*R,c*c/(2*V*R))
        for h in (.25,1.,4.): e=float(W(h,V)); s+='  %8.4f %8.4f %.4f'%(e,c-h*R,c-h*R-e)
        print(s)
    print('least error at which costs are covered (F=0): 1/T, exact, bound')
    from scipy.optimize import brentq
    for h in (.25,1.):
        f=lambda V:float(W(h,V)); g=lambda V:float(W(0.,V))-h*np.sqrt(1-V)*np.arctanh(np.sqrt(1-V))
        vs=[r[0] for r in T[h]]; pk=max(T[h],key=lambda r:r[1])[0]
        try: print('  %.2f  %.4f  %.4f'%(h,brentq(f,min(vs),pk),brentq(g,.03,pk)))
        except Exception as ex: print('  ',h,ex)
