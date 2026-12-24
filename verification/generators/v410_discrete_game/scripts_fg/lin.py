"""Linearisation of the hidden-band equilibrium in the prior (Sigma=sigma_z=1). State: cosine modes a_1..a_n of the belief on [-L,L], c=(b+ + b-)/2, o=(b+ - b-)/2 (shifts of the edges).
Control: the edge speeds. Regularisation delta*|speed|^2, delta->0. args: r vk"""
import numpy as np, sys
from scipy.optimize import brentq
def base(r,vk):
    ka=r**.5; L=brentq(lambda L:L-np.tanh(ka*L)/ka-vk,1e-9,vk+2/ka); return L,r*(L-vk)
def mats(n,r,vk):
    L,q=base(r,vk); j=np.arange(1,n+1); nu=(j*np.pi/(2*L))**2; pL=(-1.)**j/L**.5; pm=np.ones(n)/L**.5
    x,wt=np.polynomial.legendre.leggauss(4*n+40); z=L*x; wt=L*wt
    th=np.outer(j,np.pi*(z+L)/(2*L)); ph=np.cos(th)/L**.5; dph=-np.sin(th)*(j*np.pi/(2*L))[:,None]/L**.5
    Na=(ph*wt)@dph.T; mz=(ph*wt)@z; J=pL-pm      # J: [phi_n], xhat=J.a
    m=n+2; A=np.zeros((m,m)); A[:n,:n]=-np.diag(nu); N=np.zeros((m,m)); N[:n,:n]=Na
    B=np.zeros((m,2)); B[:n,0]=-(pL-pm)/(2*L); B[:n,1]=-(pL+pm)/(2*L); B[n,0]=1; B[n+1,1]=1   # speeds of c and o
    zeta=np.r_[mz,1.,0.]; M=np.zeros((m,m)); M[:n]=np.outer(J,zeta); M[n,n]=q/L; M[n+1,n+1]=q/L
    return L,q,A,N,B,M,zeta,J,pL,pm
def solve(n,r,vk,deltas):
    L,q,A,N,B,M,zeta,J,pL,pm=mats(n,r,vk); m=n+2; I=np.eye(m); par=np.r_[[(-1)**(k+1)>0 for k in range(n)],True,False]  # True: odd
    P=np.zeros((m,m)); out=[]
    mask=np.equal.outer(par,par).ravel(); idx=np.where(mask)[0]
    KN=np.kron(N.T,N.T)[np.ix_(idx,idx)]   # vec by rows: (N^T P N) -> kron(N.T,N.T)
    for d in deltas:
        S=B@B.T/d; ok=False
        for it in range(60):
            F=A.T@P+P@A+N.T@P@N-r*P+M-P@S@P
            H=np.kron(A.T-P@S,I)[np.ix_(idx,idx)]+np.kron(I,(A-S@P).T)[np.ix_(idx,idx)]+KN-r*np.eye(len(idx))
            X=np.zeros(m*m); X[idx]=np.linalg.solve(H,-F.ravel()[idx]); X=X.reshape(m,m); P=P+X
            if abs(X).max()<1e-10*(1+abs(P).max()): ok=True; break
        Ac=A-S@P; keep=[i for i in range(m) if i!=n]; Q=Ac[np.ix_(keep,keep)]; Nq=N[np.ix_(keep,keep)]
        ev=np.sort(np.linalg.eigvals(Q).real)[::-1]
        mk=np.equal.outer(par[keep],par[keep]).ravel(); ii=np.where(mk)[0]; e2=np.linalg.eigvals((np.kron(Q,np.eye(m-1))+np.kron(np.eye(m-1),Q)+np.kron(Nq,Nq))[np.ix_(ii,ii)]).real.max()
        out.append((d,ok,it,abs(Ac[:,n]).max(),ev[:4],e2)); 
    return L,out
if __name__=="__main__":
    r,vk=float(sys.argv[1]),float(sys.argv[2])
    for n in map(int,sys.argv[3].split(',')):
        L,o=solve(n,r,vk,[1,.3,.1,.03,.01,3e-3,1e-3,3e-4,1e-4,1e-5,1e-6])
        print("r %g vk %g L %.4f n %d ; diffusive rate (pi/2L)^2 %.3f"%(r,vk,L,n,(np.pi/2/L)**2))
        for d,ok,it,tr,ev,e2 in o: print("  delta %.0e conv %s it %d translation %.1e mean eig %s second moment %.4f"%(d,ok,it,tr,np.round(ev,4),e2))
