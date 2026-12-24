"""Least leak Lambda(V,m) in the two-state market (a=sigma=1) at fixed V: each solution of the quadratic-cost problem with
capacity T and price of error om is a boundary point (V,m,X/2). Interpolated in V. Uses the solver of s19."""
import sys,numpy as np; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
import two_state_gap as g
from scipy.interpolate import PchipInterpolator as I
g.N=N=12000; g.u=u=np.linspace(1,2e-4,N); g.Y=Y=1-u**2; Y[0]=0; g.Ym=(Y[1:]+Y[:-1])/2; g.dY=np.diff(Y); g.PY,g.PM=g.pot(Y),g.pot(g.Ym)
Ts=[0.,.05,.1,.25,.5,1.,2.,4.,8.]
O={0.:[-1.5,-.5,0,.3,.6,1,1.5,2.2,3,4.5,6]}
P=[(o*max(1,h**.9*2 if h>.5 else 1),h) for h in Ts for o in ([-1.5,-.7,-.2,0,.3,.6,1,1.5,2.2,3,4.5,6.5])]
om,th=map(np.array,zip(*P)); lo=np.minimum(0,om)-1.; hi=np.maximum(om,0)+4+0*th
for _ in range(46):
    m=(lo+hi)/2; d,_D=g.shoot(m,om,th); lo=np.where(d<N,m,lo); hi=np.where(d<N,hi,m)
da,A=g.shoot(lo,om,th); db,B=g.shoot(hi,om,th); R={}; drop=0; worst=0
for k,(o,h) in enumerate(P):
    n=min(da[k],db[k]); b=np.nonzero(abs(A[:n,k]-B[:n,k])>1e-4*B[:n,k])[0]; n=b[0] if len(b) else n
    V,mm,X=g.law(B[:,k],n,h); gap=hi[k]-o*(1-V)-(mm-h*X/2)
    if abs(gap)<1e-3: R.setdefault(h,[]).append((V,mm,X)); worst=max(worst,abs(gap))
    else: drop+=1
print('points kept',sum(map(len,R.values())),'dropped',drop,'largest duality difference %.1e'%worst)
for V in (.2,.5,.8):
    r=np.sqrt(1-V); Rv=r*np.arctanh(r); print('V=%.1f R=%.4f'%(V,Rv)); W=None
    for h in Ts:
        a=np.array(sorted(R[h])); 
        if not a[0,0]<=V<=a[-1,0]: print('  1/T=%.2f outside'%h); continue
        mm,X=float(I(a[:,0],a[:,1])(V)),float(I(a[:,0],a[:,2])(V)); W=W or mm
        print('  1/T=%.2f  m=%.4f  m/W0=%.3f  Lambda=%.4f  Lambda/R=%.3f  accounts/R=%.3f'%(h,mm,mm/W,X/2,X/2/Rv,max(Rv,mm*mm/2/V)/Rv))
