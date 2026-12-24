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
r,vk,n=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
for d,L,q,A,N,B,P,Ac,par,zeta,J,pL,pm in newton(n,r,vk,[1e-1,1e-2,1e-3,1e-4,1e-5,1e-6,1e-7,1e-8]):
    if d>2e-4: continue
    print("r %g vk %g L %.4f n %d delta %.0e; (pi/L)^2 %.3f (4.4934/L)^2 %.3f (pi/2L)^2 %.3f"%(r,vk,L,n,d,(np.pi/L)**2,(4.49341/L)**2,(np.pi/2/L)**2))
    m=n+2; lam=np.r_[L*(pL+pm),0,1/L]; xh=np.r_[J,0,0]
    lam0=np.r_[L*(pL+pm),0,0]; 
    for name,sel in (("even",par),("odd",~par)):
        i=np.where(sel)[0]; w,V=np.linalg.eig(Ac[np.ix_(i,i)]); o=np.argsort(-w.real)
        print("  %s eig"%name,np.round(w[o].real,3)[:4],"fast %.0f"%w.real.min())
        for j in o[:2]:
            v=np.zeros(m); v[i]=V[:,j].real; v/=np.linalg.norm(v[:n])+1e-30
            print("     mode %.3f: o %.4f c-zeta %.4f lam1 %.4f xhat %.4f zeta %.4f"%(w[j].real,v[n+1],v[n]-zeta@v,lam@v,xh@v,zeta@v))
    # impulse projector: fast eigenvector of each parity block
    Pi=np.eye(m)
    for sel in (par,~par):
        i=np.where(sel)[0]; w,V=np.linalg.eig(Ac[np.ix_(i,i)]); j=np.argmin(w.real); Wi=np.linalg.inv(V); Pi[np.ix_(i,i)]-=np.real(np.outer(V[:,j],Wi[j]))
    e=np.zeros(m); e[1]=1; e=Pi@e; z=Pi@N@e; print("  even perturbation cos(pi z/L), after jump: o %.4f lam1 %.4f ; noise of c %.4f, of zeta %.4f"%(e[n+1],lam@e,z[n],zeta@z))
    e=np.zeros(m); e[0]=1; e=Pi@e; z=Pi@N@e; print("  odd perturbation, after jump: c %.4f zeta %.4f xhat %.4f; noise of o %.4f"%(e[n],zeta@e,xh@e,z[n+1]))
