"""Cosine scheme of module fg: dQ-part of the common shift of the edges, (i) for cos(pi z/L), which violates the edge condition, right after the correction; (ii) for the slowest even mode, normalised to o=1, which obeys it."""
import sys,numpy as np; from lin2f import newton
n=int(sys.argv[1]); r,vk=1.,.5
for d,L,q,A,N,B,P,Ac,par,zeta,J,pL,pm in newton(n,r,vk,[1,1e-1,1e-2,1e-3,1e-4,1e-5,1e-6,1e-7]): pass
m=n+2; Pi=np.eye(m)
for sel in (par,~par):
    i=np.where(sel)[0]; w,V=np.linalg.eig(Ac[np.ix_(i,i)]); j=np.argmin(w.real); Pi[np.ix_(i,i)]-=np.real(np.outer(V[:,j],np.linalg.inv(V)[j]))
out=[]
e=np.zeros(m); e[1]=1; e=Pi@e
i=np.where(par)[0]; w,V=np.linalg.eig(Ac[np.ix_(i,i)])
T=lambda t:np.real(V@np.diag(np.exp(w*t))@np.linalg.inv(V))
for t in (0,.001,.01,.05,.2):
    s=np.zeros(m); s[i]=T(t)@e[i]; out.append("t=%g: %.4f"%(t,(Pi@N@s)[n]))
s=np.zeros(m); s[i]=V[:,np.argmax(w.real)].real; s/=s[n+1]
print("n %d  c-noise after cos(pi z/L), mean state at "%n,"  ".join(out),"| slow width mode, o=1: %.4f"%(Pi@N@s)[n])
