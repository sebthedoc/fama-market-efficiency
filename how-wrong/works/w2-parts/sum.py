"""Numbers of the section on the four parts of the error. Runs in a second."""
import numpy as np
from scipy.optimize import brentq
def law(y,m): th=1-1/m; v=(3*y+1)/(y+1)**2; z=2*np.sqrt(th)/m/((y+1)*np.sqrt(y-1)); V=1-(np.sqrt(z*z+1-th*v)-z)**2; return V,V-th*v
def at(K,m): return law(1+np.exp(brentq(lambda u:np.log(law(1+np.exp(u),m)[1]/K),-12,25)),m)[0]
V,K=law(99,10); d=900*(V-K); c=900*K
print('divided',d,'cost',c,'with 400 unknown: total',400+d+c,'root',(400+d+c)**.5,'without divided',(400+c)**.5,'| known firm: total',d+c,(d+c)**.5)
rng=np.random.default_rng(1); w=0; S=64
def ce(P,f,g):
    o=np.zeros(S)
    for q in np.unique(g): j=g==q; o[j]=(P[j]*f[j]).sum()/P[j].sum()
    return o
for _ in range(200):       # the identity in random finite markets
    n=rng.integers(2,5); P=rng.dirichlet(np.ones(S)); mu=rng.normal(size=S); pub=rng.integers(0,3,S); inf=[pub*4+rng.integers(0,3,S) for _ in range(n)]
    E=lambda f:(P*f).sum(); al=np.zeros(S,int)
    for i in inf: al=al*20+i
    p=rng.normal(size=20)[pub]; M=ce(P,mu,al); T=rng.uniform(.1,2,n); Kb=rng.uniform(0,1,n); x=[rng.normal(size=40)[i] for i in inf]; mj=[ce(P,mu,i) for i in inf]; C=T.sum()
    nj=[E(x[j]*(mu-p))-E(x[j]**2)/2/T[j]-Kb[j] for j in range(n)]
    tot=E((mu-M)**2)+sum(T[j]/C*E((M-mj[j])**2) for j in range(n))+2*Kb.sum()/C+2*sum(nj)/C+sum(T[j]/C*E((x[j]/T[j]-(mj[j]-p))**2) for j in range(n))
    w=max(w,abs(tot-E((mu-p)**2)))
print('identity, 200 random markets, largest difference',w)
for N in(2,3,10): b=(2*N-2)/(2*N-1); print('few rivals',N,'limit of V/2k',1/b**2,'shares cost, rent kept, restraint',(b*b,2*b*(1-b),(1-b)**2))
for m in(2,10,30): print('parts',m,'(lead, sole corrector, divided knowledge) in per cent',[(l,round(30*(l/30)**(1/3),2),round(30*at((l/30)**2,m)**.5,2)) for l in(1,5) if (l/30)**2<1/m])
