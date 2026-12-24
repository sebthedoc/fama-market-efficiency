"""Floating-point checks of the section on betting (finite spaces and quadrature)."""
import numpy as np
rng=np.random.default_rng(41); bad=0
def chk(n,ok,i=''):
    global bad; bad+=0 if ok else 1; print('ok  ' if ok else 'FAIL',n,i)
w1=-9; eq=0; w2=-9
for _ in range(20000):
    # one public atom at s; k hidden values, n public outcomes at t; extra hidden split l for non-public events
    k,n,l=rng.integers(2,6),rng.integers(2,7),3
    P=rng.dirichlet(np.ones(k*n*l)*.5).reshape(k,n,l)+1e-12; P/=P.sum(); J=P.sum(2); f=J.sum(0); pi=J/f
    E=rng.exponential(size=(k,n))**2; E/=(E*f).sum(1,keepdims=True); w=rng.dirichlet(np.ones(k))+1e-9; w/=w.sum()
    A=rng.random((k,n,l))<rng.random(); lr=np.log(E*w[:,None]/pi)[:,:,None]; pa=(P*A).sum()
    if pa>0: w1=max(w1,(P*A*lr).sum()-pa*np.log(1/pa))
    pr=J.sum(1)[:,None]; info=(J*np.log(pi/pr)).sum(); w1=max(w1,(J*np.log(E)).sum()-info)
    # faint coin, general theta and N
    th=rng.normal(size=(k,n)); N=rng.normal(size=n); N-=(f*N).sum(); M=(J*th).sum(0)/f; M0=(J*th).sum()
    w2=max(w2,(J*th*N).sum()**2-(f*N*N).sum()*(f*(M-M0)**2).sum())
    if _<200:
        e=1e-3; a=e*M; b=e*M0; I=sum((f*(1+q*a)/2*np.log((1+q*a)/(1+q*b))).sum() for q in(1,-1))
        eq=max(eq,abs(I/e**2-.5*(f*(M-M0)**2).sum()))
chk('betting inequality, non-public events, 20000 cases',w1<1e-10,f'max excess {w1:.1e}')
chk('faint coin inequality',w2<1e-12,f'{w2:.1e}'); chk('information of a faint coin = half the variance removed',eq<1e-2,f'{eq:.1e}')
# learning paid by effort: constant drift th=b1*v+b2*z, independent signs; F=flow. effort = I(th;Q_t) by I-MMSE, computed directly
q=np.linspace(-60,60,60001); dq=q[1]-q[0]; g=lambda m,t:np.exp(-(q-m*t)**2/(2*t))/np.sqrt(2*np.pi*t)
for b1,b2 in((1,0),(1,.7),(.5,2)):
    gap=0; T=3.; ts=(np.arange(300)+.5)/300*T; dr=[(s1*b1+s2*b2) for s1 in(1,-1) for s2 in(1,-1)]; eff=0
    for t in ts:
        d=[g(m,t)/4 for m in dr]; tot=sum(d)+1e-300; mean=sum(m*x for m,x in zip(dr,d))/tot
        eff+=(sum(m*m*x for m,x in zip(dr,d))-mean**2*tot).sum()*dq*T/300/2
        for pr in((0,1),(2,3)):   # variance of the drift given the flow and v
            tt=d[pr[0]]+d[pr[1]]+1e-300; mm=(dr[pr[0]]*d[pr[0]]+dr[pr[1]]*d[pr[1]])/tt
            gap+=(dr[pr[0]]**2*d[pr[0]]+dr[pr[1]]**2*d[pr[1]]-mm**2*tt).sum()*dq*T/300/2
    d=[g(m,T)/4 for m in dr]; tot=sum(d)+1e-300; pv=(d[0]+d[1])/tot; h=lambda p:-(p*np.log(p+1e-300)+(1-p)*np.log(1-p+1e-300))
    info=np.log(2)-(h(np.clip(pv,0,1))*tot).sum()*dq
    chk(f'information <= effort/2, loads {b1},{b2}',info<=eff+2e-4 and (b2>0 or abs(info-eff)<1e-3),f'{info:.5f} <= {eff:.5f}')
    chk('  gap formula',abs(eff-gap-info)<1e-3,f'effort - information {eff-info:.5f}, formula {gap:.5f}')
# batch: value +-1 with asymmetric nonlinear orders
u=np.linspace(-40,40,80001); du=u[1]-u[0]; ph=lambda x:np.exp(-x*x/2)/np.sqrt(2*np.pi)
for xa,xb,pp in((1,-1,.5),(2,.3,.5),(3,-.2,.2),(.2,-4,.7)):
    a_=pp*ph(u-xa); b_=(1-pp)*ph(u-xb); f=a_+b_+1e-300; p=(a_-b_)/f; mu=2*pp-1
    m=((a_*xa*(1-p)+b_*xb*(-1-p)).sum())*du; hh=(f*(p-mu)**2).sum()*du; G=1-mu**2-hh; uh=(a_*(u-xa)+b_*(u-xb))/f; s=(f*uh**2).sum()*du
    chk(f'batch shares {xa},{xb},{pp}',m*m/hh<=s+1e-9 and m*m/G<=1-s+1e-9,f'{m*m/hh:.4f}<={s:.4f}, {m*m/G:.4f}<={1-s:.4f}')
# identity with an extra public signal: a public bit equal to v with probability .7 is shown at T/2
def H2(p): p=np.clip(p,1e-300,1); return -(p*np.log(p)+(1-p)*np.log(np.clip(1-p,1e-300,1)))
for b1,b2 in((1,0),(1,.7),(.5,2)):
    T=3.; n=300; sig=np.array([[b1+b2,1],[b1-b2,1],[-b1+b2,-1],[-b1-b2,-1]]); res={}
    for extra in(0,1):
        ex=0; cv=0
        def dens(t,s):   # joint density of drift state, flow and public bit s
            like=[1.]*4 if s==0 else [.7 if k*s>0 else .3 for k in sig[:,1]]
            return [g(m,t)/4*l for m,l in zip(sig[:,0],like)]
        for t in (np.arange(n)+.5)/n*T:
            for bit in ((1,-1) if extra and t>T/2 else (0,)):
                d=dens(t,bit); tot=sum(d)+1e-300; mean=sum(m*x for m,x in zip(sig[:,0],d))/tot
                for i in((0,1),(2,3)):
                    tt=d[i[0]]+d[i[1]]+1e-300; mm=(sig[i[0],0]*d[i[0]]+sig[i[1],0]*d[i[1]])/tt; ex+=((mm-mean)**2*tt).sum()*dq*T/n/2
                cv+=((sum((m-mean)*k*x for (m,k),x in zip(sig,d))/tot)**2*tot).sum()*dq*T/n
        info=np.log(2); vr=0
        for bit in ((1,-1) if extra else (0,)):
            d=dens(T,bit); tot=sum(d)+1e-300; pv=(d[0]+d[1])/tot; info-=(H2(pv)*tot).sum()*dq; vr+=((2*pv-1)**2*tot).sum()*dq
        res[extra]=(info,ex,vr,cv)
    a0,a1=res[0],res[1]
    chk(f'identity, flow only, loads {b1},{b2}',abs(a0[0]-a0[1])<1e-3 and abs(a0[2]-a0[3])<2e-3,f'learned {a0[0]:.5f} explained {a0[1]:.5f}; variance {a0[2]:.5f} vs {a0[3]:.5f}')
    chk('  with a public bit: strict inequality',a1[0]>a1[1]+1e-3 and a1[2]>a1[3]+1e-3,f'learned {a1[0]:.5f} > explained {a1[1]:.5f}; variance {a1[2]:.5f} > {a1[3]:.5f}')
# identity with flow and signal: order b1*v+b2*z, value c1*v+c2*z, dD=sqrt(rho)*value dt+dB'; two-dimensional quadrature, Gauss-Legendre in time
sg=np.array([(1,1),(1,-1),(-1,1),(-1,-1)]); X,W=np.polynomial.legendre.leggauss(24)
for b1,b2,c1,c2,rho in((1,.7,1,0,1.),(.5,1.5,1,.8,.5),(0,1,1,-.6,2.),(1,.7,1,.4,0.)):
    T=1.5; pr=.35; pz=np.where(sg[:,0]>0,pr,1-pr)*.5; o=sg@[b1,b2]; mu=sg@[c1,c2]; v=sg[:,0]
    def dens(t):
        z=np.linspace(-1,1,501); R=8*np.sqrt(t); qa=z*(R+abs(o).max()*t); da=z*(R+np.sqrt(rho)*abs(mu).max()*t); n=lambda x,m:np.exp(-(x-m*t)**2/(2*t))/np.sqrt(2*np.pi*t)
        return np.array([w*np.outer(n(qa,a),n(da,np.sqrt(rho)*m)) for w,a,m in zip(pz,o,mu)]),(qa[1]-qa[0])*(da[1]-da[0])
    A=B=C=Y=E2=0
    for tx,tw in zip(X,W):
        t=(tx+1)/2*T; d,c=dens(t); tw=tw*T/2*c; f=d.sum(0)+1e-300; yb=np.tensordot(o,d,1)/f; pb=np.tensordot(mu,d,1)/f
        for i in((0,1),(2,3)):
            g2=d[list(i)].sum(0)+1e-300; A+=tw*((np.tensordot(o[list(i)],d[list(i)],1)/g2-yb)**2*g2).sum()/2; B+=tw*rho*((np.tensordot(mu[list(i)],d[list(i)],1)/g2-pb)**2*g2).sum()/2
        C+=tw*(((np.tensordot(o*v,d,1)/f-yb*np.tensordot(v,d,1)/f)**2+rho*(np.tensordot(mu*v,d,1)/f-pb*np.tensordot(v,d,1)/f)**2)*f).sum()
        Y+=tw*(np.tensordot(o*o,d,1)-yb**2*f).sum()/2; E2+=tw*rho*(np.tensordot(mu*mu,d,1)-pb**2*f).sum()/2
    d,c=dens(T); f=d.sum(0)+1e-300; pv=d[:2].sum(0)/f; info=H2(np.array(pr))-(H2(pv)*f).sum()*c; vr=((2*pv-1)**2*f).sum()*c-(2*pr-1)**2
    chk(f'identity, flow and signal, order {b1},{b2}, value {c1},{c2}, rho {rho}',abs(info-A-B)<1e-5 and abs(vr-C)<1e-5 and info<=Y+E2+1e-9,f'learned {info:.6f} = flow {A:.6f} + signal {B:.6f} (diff {info-A-B:.1e}); bound {Y+E2:.4f}; variance {vr:.6f} vs {C:.6f}')
# the floor is the root of kappa V^2+2aV=Sigma
k,a,S=rng.exponential(size=(3,10000)); w=S/(a+np.sqrt(a*a+k*S)); chk('floor solves the quadratic',np.abs(k*w*w+2*a*w-S).max()<1e-9)
print('failures',bad)
raise SystemExit(1 if bad else 0)
