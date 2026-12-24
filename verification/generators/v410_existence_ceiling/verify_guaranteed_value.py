# Checks for the section on the guaranteed value. Interval arithmetic (mpmath.iv) for the table; floating point where stated. No random numbers.
import math
from mpmath import iv, mpf
iv.dps=30
a,k,S,sz=iv.mpf('0.25'),iv.mpf('0.1'),iv.mpf(1),iv.mpf(1)
vk=iv.sqrt(2*k); V0=S/(2*a); u=(4*k/(iv.pi*V0))**(iv.mpf(1)/3)
g=u*V0; b=sz*iv.sqrt(S-2*a*g)/g; Phi=sz*iv.sqrt(S)*(1-u)**iv.mpf('1.5'); T0=-iv.log(1-u)/(2*a); m2=V0
fails=0
def ok(name,c):
    global fails; fails+=(not c); print("  %-62s %s"%(name,"ok" if c else "FAIL"))
def loss(T,N,e,h,M):
    T,N,e,h,M=[iv.mpf(str(z)) for z in(T,N,e,h,M)]
    cells=math.ceil(float((T/h).b)-1e-12)
    N1=e*(N-vk)-Phi
    d=4*cells*iv.exp(-M*M/(8*b*b*iv.exp(2*a*h)*V0))
    r=iv.sqrt(m2)+N+vk
    e1=iv.sqrt(d)*(iv.sqrt(3)*b*V0+e*iv.sqrt(V0))+r*(b*iv.sqrt(V0*d)+e*d)
    e2=M*(iv.sqrt(V0*d)+r*d)
    return N1,d,T0*Phi/T+e*e*m2/(4*N1)+e1+e2
print("benchmark a=1/4, Sigma=sigma_z=1, k=1/10")
print("  Phi in",Phi); print("  T0 in",T0); print("  beta in",b); print("  gamma in",g)
ok("gamma >= k/pi (rate increases in v from gamma on)", (g-k/iv.pi).a>0)
ok("rate at gamma equals Phi (difference contains 0, width<1e-20)", 0 in (b*g-vk*b*iv.sqrt(2*g/iv.pi)-Phi) and (b*g-vk*b*iv.sqrt(2*g/iv.pi)-Phi).delta<mpf('1e-20'))
import itertools
def fl(eta):  # floating point search for good parameters
    best=None
    P,t0,bb,v0,kk=[float(z.mid) for z in(Phi,T0,b,V0,vk)]
    for c in [1.03,1.05,1.1,1.2,1.4,1.7,2,2.5,3,4,6]:
        T=round(c*t0*P/eta,1)
        for N,e,h in itertools.product((10,20,30,50,100,300),(.02,.03,.05,.1,.2,.3),(.1,.15,.2,.25,.3,.5)):
            n1=e*(N-kk)-P
            if n1<=0: continue
            base=t0*P/T+e*e*v0/(4*n1)
            if base>=eta: continue
            r=math.sqrt(v0)+N+kk
            def f(M):
                d=4*math.ceil(T/h-1e-12)*math.exp(-M*M/(8*bb*bb*math.exp(.5*h)*v0)); s=math.sqrt(d)
                return base+s*(math.sqrt(3)*bb*v0+e*math.sqrt(v0))+r*(bb*math.sqrt(v0)*s+e*d)+M*(math.sqrt(v0)*s+r*d)-eta
            lo,hi=5.,60.
            if f(hi)>0: continue
            for _ in range(40):
                m=(lo+hi)/2; lo,hi=(lo,m) if f(m)<=0 else (m,hi)
            M=math.ceil(hi*10+1e-9)/10
            if best is None or (hi<best[0]): best=(hi,T,N,e,h,M)
    return best
print("table: eta, T, N, eps, h, M0; loss bound certified at the printed parameters")
for eta in(.20,.10,.05,.02):
    hi,T,N,e,h,M=fl(eta); N1,d,L=loss(T,N,e,h,M)
    print("  eta=%.2f T=%.1f N=%g eps=%g h=%g M0=%.1f  (search value %.2f) loss <= %.5f"%(eta,T,N,e,h,M,hi,float(L.b)))
    ok("N1>0, M0>=eps, loss<=eta (interval)", N1.a>0 and M>=e and L.b<=iv.mpf(str(eta)).a)
print("private start: cost sigma_z sqrt(V0/(2a)) = %.4f"%float((sz*iv.sqrt(V0/(2*a))).mid))
# linear rule on a block: exact moments of E int e^{-at} zeta x dt against the bound (floating point)
def cost(gain,aa,T=30.,n=60000):
    v0=1/(2*aa); dt=T/n; v=v0; w=0.; c=0.  # w: E[zeta m_t]; x=gain(mu-m), started at mu_0=zeta
    # cov(zeta,mu_t)=v0 e^{-at}; dm=-a m dt+gain v dQ, dQ=gain(mu-m)dt+dB
    for i in range(n):
        t=i*dt; q=v0*math.exp(-aa*t)-w; c+=math.exp(-aa*t)*gain*q*dt
        lam=gain*v; w+=(-aa*w+lam*gain*q)*dt; v+=(1-2*aa*v-lam*lam)*dt
    return c
for aa in(.25,1.):
    bd=math.sqrt(1/(2*aa)/(2*aa)); cs=[cost(G,aa) for G in(.1,1.,5.,20.)]
    print("  a=%.2f bound %.4f costs"%(aa,bd),["%.4f"%z for z in cs]); ok("cost below the bound (floating point)",max(cs)<bd)
print("failures:",fails)
raise SystemExit(1 if fails else 0)
