"""Return rate of the width and second-moment decay in the linearised equilibrium, delta->0 at n modes. args: r n ; vk is chosen so that L=1.5 (or given)."""
import sys,numpy as np; from lin2f import newton
r=float(sys.argv[1]); ka=r**.5; vk=float(sys.argv[2]) if len(sys.argv)>2 else 1.5-np.tanh(1.5*ka)/ka
ns=(10,20,30); res=[]
for n in ns:
    for d,L,q,A,N,B,P,Ac,par,zeta,J,pL,pm in newton(n,r,vk,[1,1e-1,1e-2,1e-3,1e-4,1e-5,1e-6]): pass
    m=n+2; T=np.eye(m); T[n]-=zeta; T[n,n]=1; T=T.copy()            # c -> c - zeta, and keep zeta apart: use coordinates (a, o, chat=c-zeta), zeta
    R=np.zeros((m+1,m)); R[:n,:n]=np.eye(n); R[n+1,n+1]=1; R[n]=-zeta; R[n,n]=0   # here zeta=K+c so c-zeta=-K: function of a
    # quotient by translation: (a,o)
    k=[i for i in range(m) if i!=n]; Q=Ac[np.ix_(k,k)]; Nq=N[np.ix_(k,k)]; tr=abs(Ac[:,n]@np.eye(m)[:,n]) if 0 else 0
    # remove the residual dependence on the translation: evaluate the feedback at c=-K (zeta=0)
    E=np.eye(m)[:,k]; E[n]=-np.r_[zeta[:n],0]; Q=(Ac@E)[k]; Nq=(N@E)[k]
    pk=par[k]; ii=np.where(np.equal.outer(pk,pk).ravel())[0]; I=np.eye(m-1)
    e1=np.sort(np.linalg.eigvals(Q[np.ix_(pk,pk)]).real)[::-1][:2]; e1o=np.linalg.eigvals(Q[np.ix_(~pk,~pk)]).real.max()
    e2=np.linalg.eigvals((np.kron(Q,I)+np.kron(I,Q)+np.kron(Nq,Nq))[np.ix_(ii,ii)]).real.max()
    res.append((e1[0],e1o,e2)); print("r %g vk %.4g L %.4f n %d: width mode %.4f, next even %.3f, odd %.3f, second moment %.4f"%(r,vk,L,n,e1[0],e1[1],e1o,e2))
R=np.array(res); ext=R[2]+(R[2]-R[1])*(1/ns[2])/(1/ns[1]-1/ns[2]); m0=(-r+(r*r+72*q/L**3)**.5)/2
print("   extrapolated in 1/n: width %.4f odd %.3f second moment %.4f ; slow formula: rate %.4f, sqrt(18r)/L %.4f"%(*ext,-m0,-(18*r)**.5/L))
