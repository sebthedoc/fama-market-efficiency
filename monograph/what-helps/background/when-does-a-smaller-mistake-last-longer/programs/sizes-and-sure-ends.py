"""Own check for this text. Formulas against runs that do not contain them. Standard library + numpy."""
import math, numpy as np
rng=np.random.default_rng(12)
s2=0.01                                   # spread 10% a year, payout without trend
def T(b,d): # mean life with fixed loans and a sure end at the rate d a year
    if d==0: return 2*math.log(1/b)/s2
    return (1-b**(-.5+math.sqrt(.25+2*d/s2)))/d
print("A. life with fixed loans and a sure end: formula, run (bridge-corrected, 20000 paths)")
def run(b,d,n=20000,dt=.05,tmax=1500):
    x=np.zeros(n); t=np.zeros(n); alive=np.ones(n,bool); L=math.log(b); k=0
    end=rng.exponential(1/d,n)
    while alive.any() and k*dt<tmax:
        i=np.flatnonzero(alive); x0=x[i]; x1=x0-s2/2*dt+math.sqrt(s2*dt)*rng.standard_normal(len(i))
        hit=(x1<=L)|(rng.random(len(i))<np.exp(-2*np.maximum(x0-L,0)*np.maximum(x1-L,0)/(s2*dt)))
        k+=1; now=k*dt; x[i]=x1; e=end[i]<=now
        done=hit|e; j=i[done]; t[j]=np.minimum(now,end[j]); alive[j]=False
    return t.mean()
for b,d in((.75,.02),(.5,.02),(.5,.05),(.375,.05)): print(f"  b {b} end {d}: {T(b,d):6.2f} {run(b,d):6.2f}")
print("B. price limit L with own money y: error x life peaks at L*; from the loosest limit (1/(1+y)) to L* a stricter limit makes the sum larger")
for y in(.75,.8,.9):
    lo,hi=1-y,1/(1+y); g=np.linspace(lo+1e-6,hi-1e-6,20001)
    for d in(0,.01,.02,.05,.1,.2,.5):
        w=[(y/(1-L)-1)*T(L*y/(1-L),d) for L in g]; m=int(np.argmax(w))
        print(f"  y {y} sure end {d:4}: L* {g[m]:.3f} sum {w[m]:6.2f}  part of the range where stricter is worse {(hi-g[m])/(hi-lo):.0%}")
print("C. chance of ending a year = d + k e^p : sum of error per episode, arithmetic of e/(d + k e^p)")
k=.05
for p in(.5,1,2,3):
    for d in(0,.05,.1):
        out=[]
        for e in(1,.7):
            lam=d+k*e**p; out.append(e/lam)
        rule=(p-1)*k     # rate needed at e=1
        print(f"  p {p} d {d}: sum at 1.0 {out[0]:.2f}, at 0.7 {out[1]:.2f}; needed rate at 1.0: {max(rule,0):.2f}")
print("D. supply case, own integration (RK4): correctors hold e at e0 or are absent")
def boom(cap,mu=.12,a=.8,c=4.,v=2.,lam=.8,rho=7/3,F=1.,d=0.,H=400,dt=.002):
    z=1.;t=0.;area=0.;neg=0.;peak=-9
    def f(F,z):
        e=F-lam*(z-1)
        if cap is not None: e=min(e,cap)
        ep=max(e,0)
        return c*ep*(1-F/v)-a*F, mu*(1+rho*ep/lam)-mu*z, e
    tend=None
    while t<H:
        k1=f(F,z);k2=f(F+dt/2*k1[0],z+dt/2*k1[1]);k3=f(F+dt/2*k2[0],z+dt/2*k2[1]);k4=f(F+dt*k3[0],z+dt*k3[1])
        e=k1[2]; peak=max(peak,e); q=math.exp(-d*t); area+=max(e,0)*dt*q; neg+=max(-e,0)*dt*q
        F+=dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); z+=dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); t+=dt
    return peak,f(F,z)[2],area,neg
for F0 in(.5,1.,1.5):
    p,l,A,N=boom(None,F=F0); pc,lc,Ac,Nc=boom(.15,F=F0)
    print(f"  F0 {F0}: without peak {p:.2f} last {l:.3f} sum {A:.2f} (below value {N:.2f}); held: last {lc:.3f} sum in 400 y {Ac:.1f}")
    for d in(.02,.03,.04,.05,.08):
        print(f"     sure end {d}: without {boom(None,F=F0,d=d)[2]:.2f}  held {boom(.15,F=F0,d=d)[2]:.2f}")
for mu in(.5,.8,1.2): p,l,A,N=boom(None,mu=mu); print(f"  units wear off at {mu}, belief .8: without peak {p:.2f} last {l:.3f}; held last {boom(.15,mu=mu)[1]:.3f}")
