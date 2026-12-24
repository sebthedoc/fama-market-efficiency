"""Structure of the limit delta->0: parity of eigenvalues, which outputs vanish on the slow subspace, noise of the edges. args r vk n"""
import sys,numpy as np; import lin
def newton(n,r,vk,deltas):
    L,q,A,N,B,M,zeta,J,pL,pm=lin.mats(n,r,vk); m=n+2; I=np.eye(m); par=np.r_[[(-1)**(k+1)>0 for k in range(n)],False,True] # True: even
    par=np.array([ (k+1)%2==0 for k in range(n)]+[False,True]); P=np.zeros((m,m)); idx=np.where(np.equal.outer(par,par).ravel())[0]; KN=np.kron(N.T,N.T)[np.ix_(idx,idx)]
    for d in deltas:
        S=B@B.T/d
        for it in range(60):
            F=A.T@P+P@A+N.T@P@N-r*P+M-P@S@P
            H=np.kron(A.T-P@S,I)[np.ix_(idx,idx)]+np.kron(I,(A-S@P).T)[np.ix_(idx,idx)]+KN-r*np.eye(len(idx))
            X=np.zeros(m*m); X[idx]=np.linalg.solve(H,-F.ravel()[idx]); X=X.reshape(m,m); P=P+X
            if abs(X).max()<1e-10*(1+abs(P).max()): break
        yield d,L,q,A,N,B,P,A-S@P,par,zeta,J,pL,pm
