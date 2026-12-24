"""Constants and numerical floors of the module on explicit constants (prefix ve).
Part 1: interval arithmetic (mpmath.iv). Part 2: floating-point simulation with a jumping fundamental."""
import numpy as np
from mpmath import iv, mp, mpf
iv.dps=30; mp.dps=30
I=iv.mpf; E=iv.exp; Lg=iv.log; S=iv.sqrt
fails=0
def check(name,ok):
    global fails; fails+=not ok; print(('ok   ' if ok else 'FAIL ')+name)
def beta(th):                      # ln sum_i exp(-th i^2) <= ln(1+sqrt(pi/th))
    return Lg(1+S(iv.pi/th))
def universal(L,kk,c,w,th):        # units h=1, kk=k/h^2, z=(1-w)/2-c ; returns C with Pi<=C (c0/k) V L
    c,w,th,L,kk=map(I,(c,w,th,L,kk)); z=(1-w)/2-c
    s2=c*c/(2*L); r=1/kk; p=2/z**2+4*r
    g2=4*s2*r*E(-(((1-w)/2/c)**2-1)*L); g3=(2*c*c+4*s2)*r
    br=p*(L+beta(th))+r/E(I(1))+4*th/w**2*(1+S(c*c*p+g3))**2
    return kk*E(s2/(4*kk))/S(s2)*(1+2*S(g2))*S(2*br)/L
def second(L,kk,w,th,C):           # second-moment news: Pi<=C c0 sqrt(V L/k); s^2=V<=k/C^2
    w,th,L,kk=map(I,(w,th,L,kk)); p=8/(1-w)**2
    br=p*(L+beta(th))+1/(2*kk*E(I(1)))+4*th/w**2
    return S(kk)*2*E(1/(I(4)*C*C))*S(2*br)/S(L)
PU=('0.25','0.03','0.0006')
print('universal constants, upper ends')
for nm,kk,Lm,C in(('general',I(2),'6.5',131),('centred',I(1)/2,'5',38)):
    v=universal(Lm,kk,*PU); check(f'{nm}: C(L={Lm}) <= {mp.nstr(mpf(v.b.b if hasattr(v.b,'b') else v.b),8)} <= {C}',v.b<=C)
    # claim false => u L < 1/C with L=ln(e+1/u) => L >= Lm : u L is increasing in u, so test at L=Lm
    u=1/(E(I(Lm))-E(I(1))); check(f'   u*L at L={Lm} is {mp.nstr(mpf((u*I(Lm)).a.a),6)} > 1/{C}',(u*I(Lm)).a>mpf(1)/C)
for nm,kk,Lm,C in(('second moment, general',I(2),'6',16),('second moment, centred',I(1)/2,'5',9)):
    v=second(Lm,kk,'0.08','0.004',C); check(f'{nm}: C <= {mp.nstr(mpf(v.b.b if hasattr(v.b,'b') else v.b),8)} <= {C}',v.b<=C)
    u=1/(E(I(Lm))-E(I(1))); check(f'   u*L > 1/C^2',(u*I(Lm)).a>mpf(1)/C**2)

def rhs(V,par,k,a,sz,Sig,cent,news,H=None,v0=None,F=np):   # right side of ve:eq:master, per unit of time
    iv_=F is not np; f=(lambda q:I(q)) if iv_ else float
    ex,lg,sq=(E,Lg,S) if iv_ else (np.exp,np.log,np.sqrt); pi=iv.pi if iv_ else np.pi
    c,w,s,th,l=map(f,par); k,a,sz,Sig,V=map(f,(k,a,sz,Sig,V))
    h=sq(2*k)*(1 if cent else f('0.5')); c=c*h;w=w*h;s2=(s*h)**2; tau=lg(1+2*a*s2/Sig)/(2*a)
    be=lg(1+sq(pi/th))
    if news=='gauss':
        z=(h-w)/2-c; t=ex(-c*c/(2*s2)); p=2*V/z**2+4*t; b=(h-w)/2
        QV=(sq(V)+2*sq(4*s2*ex(-b*b/(2*s2))))**2; g3=(2*c*c+4*s2)*t
        W=4*th/w**2*(sq(V)+sq(c*c*p+g3))**2
    else:
        p=8*(V+s2)/(h-w)**2; QV=V+s2; W=4*th/w**2*(V+s2)
    out=sz*sq(2*QV*(p*(l+be)+ex(-l-1)+W)/tau)
    if H: out=out+sz*sq(tau*(f(v0)+s2))/f(H)
    return out
def floor(name,F,cent,news,H=None,v0=None):
    from scipy.optimize import minimize
    args=('0.1','0.25','1','1'); g=lambda x,V:rhs(V,(0.5/(1+np.exp(-x[0])),*np.exp(x[1:])),*map(float,args),cent,news,H,v0)
    lo,hi=1e-9,1.; x=np.array([0.,-3.,-2.5 if news=='gauss' else -4.,-6.,2.2])
    def best(V,x):
        r=min((minimize(lambda y:g(y,V) if (1-np.exp(y[1]))/2>.5/(1+np.exp(-y[0])) or news!='gauss' else 1e9,x+d,method='Nelder-Mead',options=dict(maxiter=3000,maxfev=3000,xatol=1e-5,fatol=1e-8)) for d in(0,.3)),key=lambda r:r.fun); return r.fun,r.x
    for _ in range(28):
        V=np.sqrt(lo*hi)
        if news!='gauss': x[2]=np.log(np.sqrt(V)/.2236)
        fv,x2=best(V,x)
        if fv<float(F): lo=V; X=x2; x=x2
        else: hi=V
    V=float('%.2g'%(lo*.97)); par=['%.6g'%q for q in(0.5/(1+np.exp(-X[0])),*np.exp(X[1:]))]
    r=rhs('%g'%V,par,*args,cent,news,None if H is None else str(H),v0,F=iv)
    check(f'{name}: V >= {V:g} (right side {float(r.b):.6g} < surplus {F}); (c/h,w/h,s/h,theta,l)={par}',r.b<mpf(F)); return V
print('benchmark a=1/4, k=1/10, sigma_z=Sigma=1')
floor('equilibrium, long run, F=0.4655','0.4655',False,'gauss')
floor('  the same, centred','0.4655',True,'gauss')
floor('long run, elementary surplus bound only, F=0.0291','0.0291',False,'gauss')
floor('two-state news, F=0.4757','0.4757',False,'second')
# finite horizon: surplus >= (1-T/H) Pi(theta,T) for M >= eps0
a,k=I('0.25'),I('0.1'); th,T=I('0.95'),I('1.1')
from math import erfc,sqrt,exp
def pm(t,T): 
    sd=sqrt(2*(1-exp(-.5*T))); q=erfc(t/sd/sqrt(2)); return (t-sqrt(.2))*q*q/(2*sqrt(T)),q
bestv=max((pm(t,T)[0],t,T) for t in np.arange(.5,2,.01) for T in np.arange(.1,8,.02)); F0,t0,T0=bestv
q=pm(t0,T0)[1]; print(f'positive payoff bound (floating point): {F0:.5f} at theta={t0:.2f}, T={T0:.2f}, rate used eps0={q/sqrt(T0):.4f}')
def tail_iv(t,T):                  # lower bound of P(|xi|>t), xi ~ N(0,Sigma(1-e^{-2aT})/(2a)), right Riemann sum
    sd=S(2*(1-E(-T/2))); x=I(t)/sd; n=3000; d=I(6)/n
    return 2*sum((E(-(x+d*(i+1))**2/2) for i in range(n)),I(0))*d/S(2*iv.pi)
tI,TI=I('0.9'),I('2.52'); q=tail_iv(tI,TI); e0=I('0.284'); Phi=e0*(tI-S(I('0.2')))*(q-e0*S(TI)/2); H=100; Fh=Phi*(1-TI/H)
check(f'positive payoff with theta=0.9, T=2.52, rate 0.284: Phi >= {mp.nstr(mpf(Phi.a.a),6)}; horizon 100: surplus >= {mp.nstr(mpf(Fh.a.a),6)} >= 0.0283 for every M >= 0.284',Fh.a>mpf('0.0283'))
floor(f'vanishing ceiling, H={H}, E e_0^2<=2, F=0.0280 (allows epsilon=0.0003)','0.0280',False,'gauss',H,'2')

print('simulation: two-state fundamental, exact filter, orders with a private coin')
rng=np.random.default_rng(7); n=200000; N=400; tau=.5; dt=tau/N; D=np.sqrt(2); a_=.25; hh=np.sqrt(.2)/2; w=.05*hh; m=hh-w/2
for nm,g,push in(('tracking',1.5,0.),('coin: push then harvest',1.5,2.)):
    up=rng.random(n)<.7; coin=rng.random(n)<.5          # worlds (mu,coin); prior .7
    pi=np.empty((n,4)); pi[:]=[.35,.35,.15,.15]          # up/coin0, up/coin1, down/coin0, down/coin1
    p0=D*(.4); path=[]; al=np.exp(-a_*np.arange(N)*dt)
    P=np.empty((N,n),np.float32);Y=np.empty((N,n),np.float32);DI=np.empty((N,n),np.float32); sur=np.zeros(n)
    def order(r): 
        s=-push if r<N//3 else 3.
        return np.array([g,s,-g,-s if r>=N//3 else s*0+push])
    st=2*(~up)+coin
    for r in range(N):
        X=order(r); xh=pi@X; x=X[st]; p=D*(pi[:,0]+pi[:,1]-pi[:,2]-pi[:,3]); dB=rng.standard_normal(n)*np.sqrt(dt)
        y=x-xh; dI=dB+y*dt; P[r]=p;Y[r]=y;DI[r]=dI; mu=np.where(st<2,D,-D); sur+=(x*(mu-p)-np.sqrt(.2)*abs(x))*dt
        pi=pi*np.exp((X[None,:]-xh[:,None])*dI[:,None]-.5*(X[None,:]-xh[:,None])**2*dt); pi/=pi.sum(1,keepdims=True)
        f=.5*(1-np.exp(-a_*dt)); pi=(1-f)*pi+f*pi[:,[2,3,0,1]]; j=rng.random(n)<f; st=np.where(j,(st+2)%4,st)
    nu=np.exp(a_*tau)*np.where(st<2,D,-D)-p0; v=w*np.round(nu/w); A=0.;Bq=0.;ey=0.
    for r in range(N):
        z=al[r]*(p0+v)-P[r]; G=np.sign(z)*np.maximum(abs(z)-m,0); A=A+G*DI[r]; Bq=Bq+G*Y[r]*dt
    d=A-Bq; se=d.std()/np.sqrt(n); check(f'{nm}: E Z_v={A.mean():+.4f}, E int yG={Bq.mean():+.4f}, diff {d.mean():+.4f} (se {se:.4f}); surplus {sur.mean():+.4f} <= E int yG',abs(d.mean())<3.5*se and sur.mean()<Bq.mean()+3*se)
print('failures:',fails)
raise SystemExit(1 if fails else 0)
