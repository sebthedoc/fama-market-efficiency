"""Checks of the closed forms in PREDICTION.md. Floating point, fixed seed. No market data."""
import numpy as np
from scipy import integrate, optimize, stats
rng=np.random.default_rng(20261224); fails=0
def chk(name,a,b,tol):
    global fails; ok=abs(a-b)<=tol*max(1e-12,abs(b)); fails+=not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {a:.5f} against {b:.5f}")
print("B. constant impact; unit of error D=s^2/(2 lambda M), b = share of time at the cap")
for b in (1.,.5,.2,.1):
    L=1/b; l=L-1
    dens=lambda e:(1/(2*L))*(1. if abs(e)<=l else np.exp(-(abs(e)-l)))
    m=lambda k:2*(integrate.quad(lambda e:e**k*dens(e),0,l)[0]+integrate.quad(lambda e:e**k*dens(e),l,l+60)[0])
    chk(f"mass b={b}",m(0),1,1e-8)
    chk(f"V cap / V charge b={b}",m(2)/(L*L/3),1+3*b*b+2*b**3,1e-8)
    g=L*L+1; c=l*(g-l*l/3)
    chk(f"dual bound b={b}",g-c*b,m(2),1e-8)
chk("linear rule (capacity ceiling) / charge",(2/np.pi)/(1/3),6/np.pi,1e-12)
# Euler simulation, de=-lam x dt+s dW, lam=1,s^2=2 so D=1/M; volume matched
def sim(rule,n=4000,T=60.,dt=1e-3):
    e=np.zeros(n);v=u=0.;k=int(T/dt);cnt=0
    for i in range(k):
        x,e1=rule(e,dt); e=e1+np.sqrt(2*dt)*rng.standard_normal(n)
        if i>k//4: v+=np.mean(e*e);u+=np.mean(np.abs(x));cnt+=1
    return v/cnt,u/cnt
def cap(l):
    def f(e,dt):
        x=np.sign(e)*(abs(e)>l); return x,e-x*dt
    return f
def barrier(L):
    def f(e,dt):
        p=np.clip(e,-L,L); return (e-p)/dt,p
    return f
for l in (0.,1.):
    v,u=sim(cap(l)); v2,u2=sim(barrier(l+1))
    chk(f"simulated volume, cap against barrier, l={l}",u,u2,.05)
    b=1/(l+1); chk(f"simulated ratio l={l}",v/v2,1+3*b*b+2*b**3,.08)
print("A. volume of a reset: int beta sqrt(r) dt <= 4 sz^2/(beta eps)")
for beta in (1e3,1e5):
    eps=.1;M=1.;S=1.
    val=integrate.quad(lambda r:beta*np.sqrt(r)/(beta**2*r*r-S),eps**2,M)[0]
    ok=val<=4/(beta*eps); fails+=not ok; print('ok  ' if ok else 'FAIL',beta,val,4/(beta*eps))
print("C. static economy, equal informed volume (as a share v of E|D|)")
for nm,d in (("normal",stats.halfnorm()),("exponential",stats.expon()),("t4",stats.foldnorm(0))):
    if nm=="t4":
        z=np.abs(stats.t(4).ppf((np.arange(400000)+.5)/800000+.5))
    else: z=d.ppf((np.arange(400000)+.5)/400000)
    for v in (.9,.7,.5,.3):
        t=v*z.mean()
        phi=optimize.brentq(lambda p:np.maximum(z-p,0).mean()-t,0,z.max())
        C=optimize.brentq(lambda c:np.minimum(z,c).mean()-t,0,z.max())
        rc=np.minimum(z,phi);rk=np.maximum(z-C,0)
        ok=abs(rc.mean()/rk.mean()-1)<1e-6 and (rk**2).mean()>(rc**2).mean(); fails+=not ok
        print('ok  ' if ok else 'FAIL',nm,f"v={v} MAE ratio {rk.mean()/rc.mean():.4f}  MSE ratio {(rk**2).mean()/(rc**2).mean():.2f}")
print("C'. marginal tightening from (phi,C), t4 gaps: effect per unit of volume lost")
z=np.abs(stats.t(4).ppf((np.arange(2000000)+.5)/4000000+.5)); phi,C=.5,1.5
r=lambda p,c:np.where(z<p,z,np.where(z<p+c,p,z-c)); q=lambda p,c:np.clip(z-p,0,c)
h=.02; r0=r(phi,C)
for nm,p,c in (("charge",phi+h,C),("cap",phi,C-h)):
    r1=r(p,c);dv=q(phi,C).mean()-q(p,c).mean()
    print(nm,"d mean|e|/dVol %.4f  d mean e^2/dVol %.4f"%((r1-r0).mean()/dv,(r1**2-r0**2).mean()/dv),
      "change in 50/75/90/99 pct quantile of |e|:",np.round(np.quantile(r1,[.5,.75,.9,.99])-np.quantile(r0,[.5,.75,.9,.99]),4))
top=z>phi+C; print("theory: charge 2phi =",2*phi," cap 2(phi+mean excess) = %.4f"%(2*(phi+(z[top]-phi-C).mean())),"share with binding cap %.4f"%top.mean())
print("failures:",fails)
raise SystemExit(0 if not fails else 1)
