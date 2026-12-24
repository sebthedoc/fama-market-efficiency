"""Independent scheme for the linearised equilibrium: Dirichlet (sine) moments of the belief, edge values (impact lambda1, forecast xhat) as controls,
edges recovered from mass and first moment (o=-L int k, c=zeta-int z k). No regularisation. args: r vk"""
import sys,numpy as np
from scipy.optimize import brentq
def setup(n,r,vk):
    ka=r**.5; L=brentq(lambda L:L-np.tanh(ka*L)/ka-vk,1e-9,vk+2/ka); q=r*(L-vk); j=np.arange(1,n+1); nu=(j*np.pi/2/L)**2
    x,wt=np.polynomial.legendre.leggauss(3*n+60); z=L*x; wt=L*wt; th=np.outer(j,np.pi*(z+L)/(2*L)); f=j*np.pi/(2*L)
    ph=np.sin(th)/L**.5; dph=f[:,None]*np.cos(th)/L**.5; dL=f*(-1.)**j/L**.5; dm=f/L**.5
    one=ph@wt; mz=ph@(wt*z); m=n+1                         # state (a, zeta)
    o=np.r_[-L*one,0]; K=np.r_[mz,0]; Z=np.r_[np.zeros(n),1.]; c=Z-K
    # k(+-L)=(sigma+-xhat)/2, sigma=(lam-o/L)/L ; controls u=(lam,xhat)
    A=np.zeros((m,m)); B=np.zeros((m,2)); N=np.zeros((m,m)); D=np.zeros((m,2))
    A[:n,:n]=-np.diag(nu); s=-(dL-dm)/2                       # coefficient of sigma
    A[:n]+=np.outer(s,-o/L**2); B[:n,0]=s/L; B[:n,1]=-(dL+dm)/2
    N[:n,:n]=-(dph*wt)@ph.T; D[:n,1]=-one/(2*L); D[n,0]=1; B[n,1]=-1
    M=(q/L)*(np.outer(c,c)+np.outer(o,o)); return L,q,A,B,N,D,M,Z,o,c,K
def solve(n,r,vk):
    """Unknown: feedback K of u=(lam,xhat). Newton with a control cost dl*|u|^2, dl -> 0 (dl=0 in the last step)."""
    L,q,A,B,N,D,M,Z,o,c,K0=setup(n,r,vk); m=n+1; par=np.r_[[(i%2)==1 for i in range(n)],True]  # odd functions of z: True
    e=np.zeros((2,m)); e[1]=Z; I=np.eye(m); idx=np.where(np.equal.outer(par,par).ravel())[0]
    free=[(0,i) for i in range(m) if not par[i]]+[(1,i) for i in range(m) if par[i]]
    H0=(np.kron(A.T,I)-r*np.eye(m*m))[np.ix_(idx,idx)]
    def res(K,dl):
        Ac=A+B@K; Nc=N+D@K; H=H0+(np.kron(I,Ac.T)[np.ix_(idx,idx)]+np.kron(N.T,Nc.T)[np.ix_(idx,idx)])
        P=np.zeros(m*m); lu=np.linalg.solve(H,-M.ravel()[idx]); P[idx]=lu; P=P.reshape(m,m)
        R=(D.T@P@D+dl*np.eye(2))@K+B.T@P+D.T@P@N+e; return np.array([R[a] for a in free]),P,H
    K=np.zeros((2,m))
    for dl in list(np.geomspace(30,1e-4,28))+[0.]:
        for it in range(25):
            R,P,H=res(K,dl); Hi=np.linalg.inv(H); J=np.zeros((len(free),)*2)
            for k,(a,b) in enumerate(free):     # exact derivative of the residual in K[a,b]
                E=np.zeros((2,m)); E[a,b]=1; rhs=-(P@B@E+N.T@P@D@E); dP=np.zeros(m*m); dP[idx]=Hi@rhs.ravel()[idx]; dP=dP.reshape(m,m)
                dR=(D.T@P@D+dl*np.eye(2))@E+D.T@dP@D@K+B.T@dP+D.T@dP@N; J[:,k]=[dR[f] for f in free]
            X=np.linalg.solve(J,-R)
            for k,f in enumerate(free): K[f]+=X[k]
            d=abs(X).max()/(1+abs(K).max())
            if d<1e-9: break
    Ac=(A+B@K); Nc=N+D@K; G=D.T@P@D; Q=Ac[:n,:n]; Nq=Nc[:n,:n]; p=par[:n]; ii=np.where(np.equal.outer(p,p).ravel())[0]; J=np.eye(n)
    e2=np.linalg.eigvals((np.kron(Q,J)+np.kron(J,Q)+np.kron(Nq,Nq))[np.ix_(ii,ii)]).real.max()
    ev=np.sort(np.linalg.eigvals(Q[np.ix_(~p,~p)]).real)[::-1][:2]; od=np.linalg.eigvals(Q[np.ix_(p,p)]).real.max()
    return L,it,d,ev,od,e2,np.linalg.eigvals(G).real,abs(K[:,n]).max()
if __name__=="__main__":
    r,vk=float(sys.argv[1]),float(sys.argv[2]); R=[]
    for n in (8,16,24):
        L,it,d,ev,od,e2,G,tr=solve(n,r,vk); R.append(ev[0]); print("r %g vk %.4g L %.4f sine n %d it %d res %.0e: width %.4f next even %.3f odd %.3f second moment %.4f; control Hessian %s; shift dep %.1e"%(r,vk,L,n,it,d,ev[0],ev[1],od,e2,np.round(G,4),tr),flush=True)
    print("   last difference %.4f"%(R[2]-R[1]))
