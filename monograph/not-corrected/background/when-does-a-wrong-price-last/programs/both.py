"""Part 2. Units that answer and money that drains: the cubic at the level e_c against the motion; the barrier free of speed."""
import numpy as np
from market import *
rng=np.random.default_rng(7); m,s=400,6; rep=lambda x:np.repeat(x,s)
b0=rng.uniform(.3,1.6,m);beta=rng.uniform(1,9,m);rho=rng.uniform(.05,2,m);mu=10**rng.uniform(-1.3,.7,m);ec=rng.uniform(.03,.6,m);y=rng.uniform(.2,2,m);L=rng.uniform(.3,.95,m);e0=ec*rng.uniform(.2,.95,m);om=L*y*(ec-e0)
b=b0+beta*ec;B=1-1/b;h=rho*ec;x=B-h-ec; k=np.flatnonzero((x>.02)&(b>1.02)); b0,beta,rho,mu,ec,y,L,e0,om,b,B,h,x=(q[k] for q in(b0,beta,rho,mu,ec,y,L,e0,om,b,B,h,x)); m=len(k)
R=beta*(b-1)/b**2;D=b-1;l=L*x;nu=mu*rho
P=(1-l)*(mu+D)+l*y+nu;Q=(1-l)*mu*D+l*y*(mu+D)+nu*D;T=(1-l)*l*y*mu*D; Rs=(mu*P+Q-np.sqrt((mu*P-Q)**2+4*mu*T))/(2*mu)
def lead(i): return np.roots([1-l[i],P[i]-R[i],Q[i]-mu[i]*R[i],l[i]*y[i]*mu[i]*D[i]]).real.max()
r=np.array([lead(i) for i in range(m)]); print("cubic: sets",m," sign of the largest real part agrees with R<R*:",np.sum((r<0)==(R<Rs)))
p={k:rep(q) for k,q in dict(b0=b0,beta=beta,e0=e0,y=y,L=L,om=om,mu=mu,rho=rho).items()}
f1,f2=roots(b0,beta,1.); H=rho*np.where(np.isfinite(f2),f2,0)/(1+rho); g=np.linspace(0,1,1501)[:,None]*e0; barrier=((b0+beta*g)*(1-g-H)).max(0)>1
Bs=np.tile([0,.15,.35,.55,.75,.95],m);w=10**rng.uniform(-2,.5,m*s);hs=rep(H)*rng.uniform(0,1,m*s); n=np.arange(m*s)%s==0
Bs=np.where(n,rep(B)*1.002,Bs);w=np.where(n,rep(x/L),w);hs=np.where(n,rep(h),hs)
S,De,lo,hi=run([Bs,hs,u0(Bs,hs,w,p)],p,450,.075); sw=(hi-lo).reshape(m,s)[:,0]<.003; at=abs((hi.reshape(m,s)[:,0]-ec))<.01; clear=abs(r)>.03
print("motion near the level, away from the border:",clear.sum()," comes to rest at e_c and cubic says steady",(clear&sw&at&(r<0)).sum()," leaves and cubic says not",(clear&~(sw&at)&(r>0)).sum()," disagree",(clear&((sw&at)!=(r<0))).sum())
al=(S[0]>1e-3).reshape(m,s); q=(b0<1)&barrier; print("barrier free of speed, b0<a:",q.sum()," lasts from one of 5 random starts",(q&al[:,1:].any(1)).sum(),"; steady",(q&(r<0)).sum())
z=(b0<1)&~barrier; print("b0<a, no barrier:",z.sum()," level steady",(z&(r<0)).sum()," lasting from random",(z&(r<0)&al[:,1:].any(1)).sum()," | not steady",(z&(r>0)).sum()," lasting from random",(z&(r>0)&al[:,1:].any(1)).sum())
bad=clear&((sw&at)!=(r<0)); print("the case that disagrees: largest real part",np.round(r[bad],3)," last e from",np.round(lo.reshape(m,s)[bad,0],4),"to",np.round(hi.reshape(m,s)[bad,0],4),"level",np.round(ec[bad],4)," Lx",np.round(l[bad],3)," B",np.round(S[0].reshape(m,s)[bad,0],3))
