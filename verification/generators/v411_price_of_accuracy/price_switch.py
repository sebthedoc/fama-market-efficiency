# order two, K of rank two: fast switching n=u+m,u-m. V,m,X against l'Pl, sqrt(l'Kl), tr(P^-1K)
import numpy as np
from scipy.linalg import solve_continuous_lyapunov as lyap
A=np.array([[0,1],[-1,-2.]]);Q=np.diag([0,1.]);l=np.array([1,0]);Sg=lyap(A,-Q)
K0=[np.outer(x,x) for x in(np.array([.25,.1]),np.array([.05,.55]))]
P=.2*Sg+.4*sum(lyap(A,-Q+k) for k in K0);K=A@P+P@A.T+Q
print('eig K',np.linalg.eigvalsh(K),'eig P',np.linalg.eigvalsh(P))
u=K@l/np.sqrt(l@K@l);w,U=np.linalg.eigh(K-np.outer(u,u));m=np.sqrt(max(w[1],0))*U[:,1]
f=lambda z,n:A@z+z@A.T+Q-np.outer(n,n)
for per in(.4,.1,.025):
    p=P.copy();dt=per/40;N=int(round(16/per))*40;ac=np.zeros(3);c=0
    for i in range(N):
        n=u+m if (i//20)%2 else u-m
        if i>=N//2: ac+=[p[0,0],l@n,n@np.linalg.solve(p,n)];c+=1
        k1=f(p,n);p=p+dt*f(p+dt/2*k1,n)
    print('period',per,'V,m,X',ac/c)
print('formula   V,m,X',P[0,0],np.sqrt(l@K@l),np.trace(np.linalg.solve(P,K)))
