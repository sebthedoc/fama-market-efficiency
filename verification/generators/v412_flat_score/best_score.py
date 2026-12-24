"""Best score for capacity on demand (floating point). phi=psi', odd, 0<=x-phi<=1 for x>=0, h=1. Bound: surplus/c0 <= min_phi sup{E phi'(X): E phi(X)=0, Var X<=V}.
For given phi: dual  min A+B V s.t. for all m some rho(m): phi'(x)+rho(m) phi(x) <= A+B(x-m)^2. Joint problem is bilinear in (phi,rho): successive linear programmes with a trust region.
phi is piecewise linear in phi' (phi' = values g_i at nodes, linear between); every step is re-evaluated by an independent 1-d search over rho."""
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from multiprocessing import Pool
U=6.0; n=121; x=np.linspace(0,U,n); d=x[1]-x[0]; W=np.tril(np.ones((n,n)))*d; W[:,0]=d/2; W[np.arange(n),np.arange(n)]=d/2; W[0]=0   # phi=W g
ms=np.linspace(0,1,21); X=np.r_[-x[:0:-1],x]; far=np.array([6.5,7,8,10,14,20,40.]); 
def ev(g,B,V,it=50):
    f=W@g; F=np.r_[-f[:0:-1],f]; G=np.r_[g[:0:-1],g]; e=f[-1]-x[-1]; XX=np.r_[-far[::-1],X,far]; F=np.r_[-(far+e)[::-1],F,far+e]; G=np.r_[np.ones(7),G,np.ones(7)]
    base=G-B*(XX-ms[:,None])**2; H=lambda r:(base+r[:,None]*F).max(1); lo=np.full(len(ms),-60.);hi=-lo;q=(5**.5-1)/2
    for _ in range(it):
        c=hi-q*(hi-lo);t=lo+q*(hi-lo);s=H(c)<H(t);hi=np.where(s,t,hi);lo=np.where(s,lo,c)
    r=(lo+hi)/2; h=H(r); return h.max()+B*V,r
def solve(V,L,its=28):
    l=L-1+np.exp(-L); g=np.minimum(1,np.exp(-L+l*x)); f=W@g; g=np.where(x>L/l,1,g); 
    Bs=np.geomspace(.003,3,40); val,B=min((ev(g,b,V)[0],b) for b in Bs); start=val; val,rho=ev(g,B,V); tr=.25
    k=len(ms); nv=n+2+k; XX=np.r_[X,far,-far]; N=len(XX)
    Gm=np.zeros((N,n)); Fm=np.zeros((N,n)); G0=np.zeros(N); F0=np.zeros(N)
    for i,a in enumerate(XX):
        s=np.sign(a); b=abs(a)
        if b<=U+1e-9: j=int(round(b/d)); Gm[i,j]=1; Fm[i]=s*W[j]
        else: G0[i]=1; Fm[i]=s*W[-1]; F0[i]=s*(b-U)
    for _ in range(its):
        f=Fm@g+F0; rows=[];rhs=[]
        for j,m in enumerate(ms):
            R=np.zeros((N,nv)); R[:,:n]=Gm+rho[j]*Fm; R[:,n]=-1; R[:,n+1]=-(XX-m)**2; R[:,n+2+j]=f; rows.append(R); rhs.append(-G0-rho[j]*F0)
        C=np.zeros((2*n,nv)); C[:n,:n]=-W; C[n:,:n]=W; rows.append(C); rhs.append(np.r_[1-x,np.maximum(x-.06*np.minimum(x,1),0)])
        c=np.zeros(nv); c[n]=1; c[n+1]=V; ok=False
        for _ in range(4):
            bd=[(max(.003,a-tr),min(2,a+tr)) for a in g]+[(None,None),(0,None)]+[(-8*tr,8*tr)]*k
            r=linprog(c,A_ub=sp.csr_matrix(np.vstack(rows)),b_ub=np.concatenate(rhs),bounds=bd,method='highs')
            if r.status: tr/=4; continue
            v2,r2=ev(r.x[:n],r.x[n+1],V)
            if v2<val-1e-7: imp=val-v2; g=r.x[:n];B=r.x[n+1];rho=r2;val=v2;tr=min(tr*1.6,1);ok=True;break
            tr/=4
        if not ok or imp<2e-6: break
    return start,val,B,g
def job(a):
    V,L=a; return (V,L)+solve(V,L)
if __name__=="__main__":
    S=[1.2,1.3,1.4,1.57,1.8,2,2.5]; T=[(s*s/3,L) for s in S for L in (.8,1.8,3.)]
    with Pool(8) as p: R=p.map(job,T,chunksize=1)
    out={}
    for V,L,s,v,B,g in R: out.setdefault(V,[]).append((v,s,L,B,g))
    for V in out:
        s=(3*V)**.5; b=min(out[V],key=lambda z:z[0]); con=2*V*np.log(np.e+1/(2*V)); print("s=%.2f V/h^2=%.4f hidden order %.4f | one-parameter score %.4f | best found %.4f (starts: %s) | C centred: attained %.4f best %.4f"%(s,V,1-1/s,min(z[1] for z in out[V]),b[0],[round(float(z[0]),4) for z in out[V]],(1-1/s)/con,b[0]/con))
        if abs(s-1.57)<.01: print("  phi' at x=0,.25,..3:",np.round(b[4][::5][:13],3).tolist())
