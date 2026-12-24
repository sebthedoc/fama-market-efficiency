# Checks for the floor under conditional positive dependence. Floating point only; seeds fixed.
import os
os.environ.setdefault("OMP_NUM_THREADS","1"); os.environ.setdefault("OPENBLAS_NUM_THREADS","1"); os.environ.setdefault("VECLIB_MAXIMUM_THREADS","1")
import numpy as np
fails=0
def ck(name,ok,info=""):
    global fails; fails+=not ok; print(("ok   " if ok else "FAIL ")+name,info)
E=np.e
print("== 1. constants (m=1)")
def K_of(p):
    A=(1/(p-1))/(p/(p-1))**p; C=p*(p-1)*A**(2/p); s=1-2/p
    a=np.sqrt(2*C/(E*s))/np.sqrt(2); z=np.exp(np.linspace(-4,4,400001)); f=a*z**(s/2)+.5/np.sqrt(z)+(p-1)/p
    i=f.argmin(); return f[i],z[i],a,C
for p in (2.2,2.3,2.4,2.5,2.8,3,3.2,3.5,4): k,z,a,C=K_of(p); print(f"  p={p}: K={k:.5f} zeta={z:.4f} a={a:.5f} C={C:.5f} 2/K^2={2/k**2:.5f}")
K3=K_of(3)[0]; K4=K_of(4)[0]
ck("p=4 reproduces the sketch constant 2.8811",abs(K4-2.8811)<1e-4)
ck("p=3: K<2.53",K3<2.53,f"K={K3:.6f}, 2/K^2={2/K3**2:.5f}, 1/(2K^2)={.5/K3**2:.5f}")
g=lambda e:np.where(e<=0,0,np.where(e<1.5,4/27*np.abs(e)**3,e-1)); g1=lambda e:np.where(e<=0,0,np.where(e<1.5,4/9*e**2,1.)); g2=lambda e:np.where((e<=0)|(e>=1.5),0,8/9*e)
C3=6*(4/27)**(2/3); e=np.linspace(1e-6,20,2000001)
ck("g>=(e-1)+",(g(e)-np.maximum(e-1,0)).min()>-1e-12); ck("g''<=C g^(1/3)",(g2(e)-C3*np.cbrt(g(e))).max()<1e-9,f"C={C3:.5f}")
ck("g<=e^2/4",(g(e)-e*e/4).max()<1e-12); ck("g'<=2e/3",(g1(e)-2*e/3).max()<1e-12); ck("g'^2<=2g",(g1(e)**2-2*g(e)).max()<1e-12)
v=np.exp(np.linspace(-40,20,6000001)); k1=(np.cbrt(v)*np.log1p(1/v)).max(); k2=(np.sqrt(v)*np.log1p(1/v)).max()
c0,c1=2*k1*C3*4**(1/3),4*np.sqrt(2)*k2
print(f"  kappa1={k1:.5f} kappa2={k2:.5f}; K(w)=2/3+sqrt({c0:.4f}+{c1:.4f} w)")
ck("k1<1.13,k2<0.81",k1<1.13 and k2<.81); ck("6.03+4.56w dominates",c0<6.03 and c1<4.56)
w=np.linspace(0,1e4,1000001); KB=lambda w:2/3+np.sqrt(6.03+4.56*w)
ck("K(w)^2<=10+8w",(KB(w)**2-10-8*w).max()<=0)
sz=Sig=1.;a=.25;k=.1;vk=np.sqrt(2*k)
print(f"  benchmark: centred floor at Pi=0.4656: {2*k*.4656**2/K3**2:.6f}; general dependent: {.5*k*.4656**2/K3**2:.6f}; at Pi_min=0.02915 general: {.5*k*.02915**2/K3**2:.2e}")

print("== 2. projection: brute one-step Bayes against b and theta, non-centred rules")
rng=np.random.default_rng(7); mu=np.linspace(-6,6,12001); X,W=np.polynomial.hermite_e.hermegauss(40); W=W/W.sum()
sg=lambda z:1/(1+np.exp(-3*z)); sp=lambda z:np.logaddexp(0,3*z)/3
G=lambda z:sp(z)**2; G1=lambda z:2*sp(z)*sg(z); G2=lambda z:2*sg(z)**2+6*sp(z)*sg(z)*(1-sg(z))
def onestep(rho,x,dt):
    s=np.sqrt((1-np.exp(-2*a*dt))/(2*a)); u0=rho@G(mu-rho@mu); xh=rho@x; A=B=0
    for xi,wt in zip(X,W):
        dQ=np.sqrt(dt)*xi; q=rho*np.exp(x*dQ-.5*x*x*dt); Z=q.sum(); q/=Z; m=np.exp(-a*dt)*mu; pr=q@m
        u=sum(wj*(q@G(m+s*xj-pr)) for xj,wj in zip(X,W)); A+=wt*Z*(u-u0); B+=wt*Z*(u-u0)*(dQ-xh*dt)
    return A/dt,B/dt
def terms(rho,x,e,g,g1,g2):
    xh=rho@x; lam=rho@(x*e); u=rho@g(e)
    return rho@(g1(e)*(-a*e-lam*(x-xh))+.5*g2(e)*(1+lam**2)), rho@((x-xh)*g(e))-lam*(rho@g1(e)), u, lam
def post():
    c=rng.uniform(-1.2,1.2,3); sd=rng.uniform(.15,.6,3); q=rng.dirichlet(np.ones(3))
    r=sum(qi*np.exp(-.5*((mu-ci)/si)**2)/si for qi,ci,si in zip(q,c,sd)); return r/r.sum()
for t in range(4):
    rho=post(); e=mu-rho@mu; x=[1.5*e,2*np.tanh(3*(e-.3)),np.sin(2*e),-e][t]   # last two: not monotone / wrong way
    b,th,u,l=terms(rho,x,e,G,G1,G2); R=[onestep(rho,x,h) for h in (4e-4,1e-4,2.5e-5)]
    er=[max(abs(r[0]-b),abs(r[1]-th)) for r in R]; ck(f"case {t}",er[-1]<2e-3 and er[-1]<er[0]/8,"errors "+" ".join(f"{q:.1e}" for q in er))
gm=lambda m:(lambda e:m*g(e/m),lambda e:g1(e/m),lambda e:g2(e/m)/m)
worst=-9;n=0
for t in range(4000):
    rho=post(); e=mu-rho@mu; th0=rng.uniform(-1,1); x=rng.choice([1,5,40])*np.maximum(e-th0,0)+rng.exponential(3)*(e>rng.uniform(-1,1))
    m=vk/2; gg=gm(m); b,th,u,l=terms(rho,x,e,*gg)
    worst=max(worst,b-.5*C3*m**(-4/3)*(1+l*l)*np.cbrt(u)); n+=1
ck("drift bound, 4000 random nondecreasing non-centred rules",worst<=1e-12,f"max excess {worst:.2e}")

print("== 3. where decoys leave the class: price pushed up by E in a rare world of posterior weight w")
Ee=1.2;gam=.01;m=vk/2;gg=gm(m)
for wt in (1e-4,1e-3,1e-2,.1):
    r1=np.exp(-.5*(mu+Ee)**2/gam); r0=np.exp(-.5*mu**2/gam); r1/=r1.sum(); r0/=r0.sum(); rho=(1-wt)*r0+wt*r1; e=mu-rho@mu
    beta=20.; bias=.3; f=wt*r1/np.maximum(rho,1e-300); x=beta*((1-f)*mu+f*(mu+Ee+bias))   # E[x|F,mu]
    lam=rho@(x*e); xh=rho@x; tail=min(((x-xh)*rho)[i:].sum() for i in range(0,mu.size,20))
    print(f"  w={wt:g}: lambda={lam:+.4f}, min_t E[(x-xhat)1(e>t)|F]={tail:+.2e} ->",("dependence fails" if tail<-1e-12 else "holds"))
    if wt==1e-2: ck("push decoy violates the dependence condition",tail<-1e-9)

print("== 4. stationary lattice filter (exact discrete Bayes model), long-run identities")
def sim(rule,T,h,seed,centred,m,zeta=1.15,dx=.02):
    r=np.random.default_rng(seed); G_=np.arange(-5.5,5.5+dx/2,dx); n=G_.size; ea=np.exp(-a*h); s=np.sqrt((1-ea**2)/(2*a))
    sq=(G_[None,:]-ea*G_[:,None])/s; Pm=np.exp(-.5*sq**2); Pm/=Pm.sum(1,keepdims=True)
    hw=int(np.ceil(7*s/dx))+3; cdf=np.cumsum(Pm,1)
    rho=np.exp(-a*G_**2); rho/=rho.sum(); i=n//2; gg=gm(m); U0=zeta*m; acc=np.zeros(9); N=int(T/h); burn=int(20/h); cnt=0; mxE=-9
    for t in range(N+burn):
        p=rho@G_; e=G_-p; x=rule(e,rho)
        if t>=burn:
            xh=rho@x; lam=rho@(x*e); S=th_abs=Bp=0.
            for sgn in (1,-1):
                ge=gg[0](sgn*e); g1e=gg[1](sgn*e); u=rho@ge; y=sgn*(x-xh)
                th=rho@(y*ge)-lam*(rho@g1e); b=rho@(g1e*(-a*sgn*e-lam*y)+.5*gg[2](sgn*e)*(1+lam*lam))
                if u<U0:
                    S+=th*th/u; Bp+=2*max(b,0)*np.log(U0/u); 
                    acc[8]+=2*b*np.log(U0/u)
                th_abs+=abs(th)
            acc[:8]+=[rho@(e*e),rho@(x*e)-vk*(rho@np.abs(x)),lam*lam,S,Bp,th_abs,lam,xh*xh]; cnt+=1
        dQ=x[i]*h+np.sqrt(h)*r.standard_normal()
        lw=x*dQ-.5*x*x*h; rho=rho*np.exp(lw-lw.max()); rho/=rho.sum(); rho=rho@Pm
        i=min(n-1,int(np.searchsorted(cdf[i],r.random())))
    return acc/cnt
def bal(f):
    def rule(e,rho):
        y=f(e); P=rho@np.maximum(y,0); N=rho@np.maximum(-y,0); q=min(P,N)
        return q*(np.maximum(y,0)/max(P,1e-300)-np.maximum(-y,0)/max(N,1e-300))
    return rule
runs=[("linear, centred",lambda e,r:.973*e,True,2e-3),("barrier L=.4 M=20, balanced, h=2e-3",bal(lambda e:20*np.sign(e)*np.maximum(abs(e)-.4,0)),True,2e-3),
("same, h=1e-3",bal(lambda e:20*np.sign(e)*np.maximum(abs(e)-.4,0)),True,1e-3),("same, h=5e-4",bal(lambda e:20*np.sign(e)*np.maximum(abs(e)-.4,0)),True,5e-4),
("barrier L=1 M=20, balanced",bal(lambda e:20*np.sign(e)*np.maximum(abs(e)-1,0)),True,2e-3),("barrier L=1 M=20, memoryless",lambda e,r:20*np.sign(e)*np.maximum(abs(e)-1,0),False,2e-3),
("one-sided 8(e-.5)+, not centred",lambda e,r:8*np.maximum(e-.5,0),False,2e-3),("step 6 sign(e)1(|e|>.8), memoryless",lambda e,r:6*np.sign(e)*(abs(e)>.8),False,2e-3)]
def job(j):
    nm,rule,cen,h=runs[j]; m=vk if cen else vk/2; return sim(rule,120,h,100+j,cen,m)
if __name__=="__main__":
    import multiprocessing as mp
    with mp.get_context("fork").Pool(3) as P: res=P.map(job,range(len(runs)),chunksize=1)
    for (nm,rule,cen,h),r in zip(runs,res):
        m=vk if cen else vk/2; V,Pi=r[0],r[1]; cap=2*C3*3/E*m**(-4/3)*(1.15*m)**(1/3)*2
        ck(nm,Pi<=K3*np.sqrt(V)/m and r[3]<=r[4]*1.02 and r[4]<=cap*1.001,
         f"V={V:.4f} Pi={Pi:+.4f} E xhat^2={r[7]:.3f} innovations={r[2]+2*a*V:.3f}(1) E[th^2/u]={r[3]:.4f} vs 2E[b ln]={r[8]:+.4f} <= 2E[b+ ln]={r[4]:.3f} <= {cap:.2f}; Pi bound {K3*np.sqrt(V)/m:.3f}")
    print("failures:",fails)
    raise SystemExit(1 if fails else 0)
