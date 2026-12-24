# Floating-point checks for the all-profile rate. Seeds fixed; about one minute on 3 processes.
import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"): os.environ[v]="1"
import numpy as np, multiprocessing as mp
Sig=sz=1.; k=.1; vk=np.sqrt(2*k); d=vk/4
# smooth step chi: 0 for x<=0, 1 for x>=1 (C^3 polynomial)
chi =lambda x:(lambda y:y**4*(35-84*y+70*y**2-20*y**3))(np.clip(x,0,1))
chi2=lambda x:(lambda y:420*y**2*(1-y)**2*(1-2*y))(np.clip(x,0,1))
def G(e,J=14):  a=np.abs(e)/d; return np.sign(e)*d*sum(chi(a-j) for j in range(1,J))
def G2(e,J=14): a=np.abs(e)/d; return np.sign(e)/d*sum(chi2(a-j) for j in range(1,J))
def block(a):
    """One block of a two-world profile (a=0). Coin c=1 with prob q: wrong-way push for half the block, then harvest.
    The posterior is an exact two-component Gaussian mixture. The coin is private, so pushes violate dependence."""
    seed,q,v0,T,n,N,beta,push,harv=a; r=np.random.default_rng(seed); h=T/n
    mu=np.sqrt(v0)*r.standard_normal(N); c=r.random(N)<q
    Y=np.zeros(N); ga=v0; dl=0.; ell=np.full(N,np.log(q/(1-q))); P=np.zeros((n,N),np.float32); dI=np.zeros((n,N),np.float32)
    lhs=np.zeros(N); surplus=np.zeros(N); VV=np.zeros(N); zmm=np.zeros(N); XX=0
    for i in range(n):
        D=push if i<n//2 else -harv; w=1/(1+np.exp(-ell)); p=Y+w*dl
        e=mu-p; nn=mu-Y-c*dl; x=beta*nn+c*D; xh=w*D
        P[i]=p; dB=np.sqrt(h)*r.standard_normal(N); dQ=x*h+sz*dB; dJ=(dQ-xh*h)/sz; dI[i]=dJ
        lhs+=G(e)*dJ; surplus+=(x*e-vk*np.abs(x))*h; VV+=e*e*h; XX=max(XX,(w*(1-w)*D*dl).min())
        # Z_mm(r,mu_r) at the start of the step
        if i: 
            tmp=np.zeros(N)
            for u in range(i): tmp+=G2(mu-P[u])*dI[u]
            zmm+=tmp*h
        ell+=D/sz**2*(dQ-beta*(mu*0)*h) - D*D*h/(2*sz**2)      # the flow is drift c*D plus an innovation given F and c
        Y+=beta*ga/sz**2*dQ; dl+=-beta*ga/sz**2*D*h; ga+=h*(Sig-beta**2*ga**2/sz**2); mu+=np.sqrt(Sig*h)*r.standard_normal(N)
    Z=np.zeros(N)
    for u in range(n): Z+=G(mu-P[u])*dI[u]
    rhs=Z-.5*Sig*zmm; df=lhs-rhs
    return [lhs.sum(),(lhs**2).sum(),rhs.sum(),(rhs**2).sum(),df.sum(),(df**2).sum(),surplus.sum(),VV.sum(),N,sz*lhs.sum()]
cases=[("honest tracking only",.0001,.3,.4,3.,0.,0.),("rare push and harvest",.1,.05,.4,4.,3.,5.),("fair coin, strong push",.5,.05,.4,4.,4.,6.),("no tracking, no push",.2,.4,.3,0.,0.,3.)]
if __name__=="__main__":
    fails=0; x=np.linspace(-20*d,20*d,200001); g=G(x,40)
    ok=((np.abs(g)<=np.abs(x)+1e-12)&(np.abs(g)>=np.abs(x)-2*d-1e-12)).all(); fails+=not ok; print("majorant |e|-2d<=|G|<=|e|:",ok)
    n=60; jobs=[(1000*i+s,q,v0,T,n,20000,b,pu,ha) for i,(nm,q,v0,T,b,pu,ha) in enumerate(cases) for s in range(8)]
    with mp.get_context("fork").Pool(3) as p: R=np.array(p.map(block,jobs,chunksize=1)).reshape(len(cases),8,-1).sum(1)
    print("identity E int G(e)dI = E Z(t,mu_t) - (Sigma/2) E int Z_mm(r,mu_r)dr, a=0, exact mixture prices")
    for (nm,*_),r in zip(cases,R):
        N=r[8]; m=lambda i:r[i]/N; se=np.sqrt((m(5)-m(4)**2)/N); ok=abs(m(4))<=4*se+.01*abs(m(0))+2e-4; ok2=m(6)<=sz*m(0)+4*se+2e-4; fails+=(not ok)+(not ok2)
        print(f"  {nm:26s} left {m(0):+.5f} right {m(2):+.5f} diff {m(4):+.5f} (se {se:.5f}) {ok}; block surplus {m(6):+.5f} <= sz*left {sz*m(0):+.5f} {ok2}")
    print("failures:",fails)
    raise SystemExit(1 if fails else 0)
