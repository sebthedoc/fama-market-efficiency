"""(2) condition (H): g(S)<kS for one trader of any capacity S. (3) N traders with rent: root of E y^2=2k, best reply with any other capacity."""
import numpy as np,sys
sys.path.insert(0,'.')
import two_state as ts
from env import solve,Vhat
from scipy.optimize import brentq
q=.5
part=sys.argv[1:]  # parts to run in parallel: H, .4, .25, .1 (none: all)
if not part or "H" in part:print("(2) (g/S)/k, and slope test (g/S-k)/S against Vhat'/2 at S=.002C")
fac=np.array([.002,.03,.1,.3,1,3,10,30,100,300])
for C in [.1,.3,1,3,10,30] if not part or "H" in part else []:
    k=Vhat(C)/2;o=solve(C,fac*C,1201);e=1e-4*C;dV=(Vhat(C+e)-Vhat(C-e))/2/e
    print("  C=%4g k=%.5f "%(C,k),' '.join('%.4f'%(x[1]/k) for x in o),' slope %.4f %.4f'%((o[0][1]-k)/o[0][0],dV/2),'conv %.0e'%max(x[4] for x in o))
if not part or part!=["H"]:print("(3) N traders with rent k: total capacity, error, 2k+|Vhat'|C*/N, net pay each; max over S of g(S)-kS relative to it, and its place S/T")
def prof(N,C,n=601):
    z,l=None,None
    for c in np.append(np.arange(.5,C,max(.5,C/12)),C):z,l,ok,nr,s=ts.solve(N,c,n,z,l)
    return z,l,ok,s
def Ey2(s,N,C):return 2*(s['rev']-s['pay'])/C
def reply(z,l,N,T,Ss,n):
    h=l[1]-l[0];p,vm,d,dd,dm,A,xp,xm=ts.parts(z[:-1],l,h,N,T);I=np.arange(n);D=np.zeros((n,n));D2=np.zeros((n,n));i=I[1:-1]
    D[i,i+1]=.5/h;D[i,i-1]=-.5/h;D2[i,i+1]=D2[i,i-1]=1/h**2;D2[i,i]=-2/h**2
    D[0,:3]=np.array([-1.5,2,-.5])/h;D[-1,-3:]=np.array([.5,-2,1.5])/h;D2[0]=D2[1];D2[-1]=D2[-2]
    # drift for own order x: A*(Xrest + x - xbar)+A^2 p/2-2q sinh ; ts uses A*N*(xp-xm)/2 = A(X-xbar)+A^2p/2 in state +
    tot=A*N*(xp-xm)/2;rest=tot-A*xp;wt=1/(1+2*q*np.cosh(l)+A**2)
    B=np.diag(.5*A**2)@D2+np.diag(rest-2*q*np.sinh(l))@D-q*np.eye(n)+q*np.eye(n)[::-1];zz=z.copy();out=[]
    for S in Ss:
        for it in range(60):
            v,g=zz[:-1],zz[-1];y=1-p+A*(D@v);r=np.append(wt*(B@v+S/2*y*y-g),v[n//2]);J=np.zeros((n+1,n+1))
            J[:n,:n]=wt[:,None]*(B+(S*y*A)[:,None]*D);J[:n,n]=-wt;J[n,n//2]=1;dz=np.linalg.solve(J,-r);zz=zz+dz
            if np.abs(dz).max()<1e-9*(1+np.abs(zz).max()):break
        out.append(zz[-1])
    return np.array(out)
for k in [k for k in [.4,.25,.1] if not part or str(k)[1:] in part]:
    Cs=brentq(lambda c:Vhat(c)-2*k,.05,40);e=1e-4;dV=(Vhat(Cs+e)-Vhat(Cs-e))/2/e
    for N in [1,2,3,10,30]:
        f=lambda C:Ey2(prof(N,C)[3],N,C)-2*k
        grid=Cs*np.array([.5,.7,.85,1,1.15,1.4]);val=[f(c) for c in grid]
        up=all(np.diff(val)<0);j=[i for i in range(5) if val[i]>0>=val[i+1]]
        if not j:print('  k=%g N=%d no root in range'%(k,N),np.round(val,3));continue
        C=brentq(f,grid[j[0]],grid[j[0]+1],xtol=1e-5);z,l,ok,s=prof(N,C);T=C/N
        net=(s['pay']-k*C)/N;R=np.concatenate([np.linspace(.2,3,29),[4,6,10,20,50]]);G=reply(z,l,N,T,R*T,601)-k*R*T
        b=G.argmax();print('  k=%g N=%2d C=%.4f V=%.4f (first order %.4f) net %.5f  best/net %.4f at S/T=%.1f  G<0 for all S/T>=%s  E y^2 decreasing: %s'%(k,N,C,s['V'],2*k-dV*Cs/N,net,G[b]/net,R[b],next((str(round(r,1)) for r,gg in zip(R,G) if gg<0),'none'),up),flush=True)
