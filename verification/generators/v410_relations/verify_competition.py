"""Checks of the section on competition: root equation, brute-force dynamic best reply, limits. Floating point."""
import numpy as np
from mpmath import mp, mpf, findroot
bad=0
def chk(n,ok,i=''):
    global bad; bad+=0 if ok else 1; print('ok  ' if ok else 'FAIL',n,i)
g=lambda m,r:((m+1)*r-1)/(r**1.5*(1+(m-1)*r))
def root(m,q):
    # first crossing on a fine grid, then bisection; also counts crossings
    r=np.linspace(1/(m+1),1-1e-9,200001); s=np.sign(g(m,r)-q); idx=np.flatnonzero(np.diff(s)!=0)
    lo,hi=r[idx[0]],r[idx[0]+1]
    for _ in range(80):
        c=(lo+hi)/2; lo,hi=(c,hi) if g(m,c)<q else (lo,c)
    return lo,len(idx)
Th=lambda r,q:q*np.sqrt(r*(1-r))/(1-q*np.sqrt(r))
def bestreply(n,kap,q,r,T=1500):
    """backward induction against rivals and prices of the candidate: returns largest |gain/beta-1| over early auctions"""
    S=r**np.arange(T+1); lam=np.sqrt(r*(1-r)*S[:-1]); bet=(1-r)/(n*lam); A=0.; dev=0; early=[]
    for t in range(T-1,-1,-1):
        l,b=lam[t],bet[t]; R=(n-1)*b
        # maximise (x+kap R)(1-l(x+R)) + qA(1-l(x+R))^2 over x (e=1)
        a2=-l+q*A*l*l; a1=(1-l*R)-l*kap*R-2*q*A*l*(1-l*R)
        x=-a1/(2*a2); 
        if a2>=0: return np.inf
        ee=1-l*(x+R); A=(x+kap*R)*ee+q*A*ee*ee
        if t<5: early.append(abs(x/b-1))
    return max(early)
ok=True; w=0
for q in (.2,.5,.8,.95):
    for n in (1,2,3,5):
        last=None
        for kap in (0,.25,.5,.75,1):
            m=n/(1+(n-1)*kap); r,c=root(m,q); T=min(1500,int(200/(-np.log(q*np.sqrt(r)))) ,int(600/(-np.log(r))))
            d=bestreply(n,kap,q,r,T); w=max(w,d); ok&=(c==1)
            P=Th(r,q); ok&=(last is None or n==1 or P>last); last=P
chk('one root; joint profit increases with the weight',ok); chk('dynamic best reply reproduces the rule',w<1e-6,f'largest relative deviation {w:.1e}')
# simulated Bayes price / joint profit at n=2, kappa=.6
rng=np.random.default_rng(5); n,kap,q=2,.6,.8; m=n/(1+kap); r,_=root(m,q); M=400000; v=rng.normal(size=M); p=np.zeros(M); S=1.; prof=0
for t in range(1,41):
    l=np.sqrt(r*(1-r)*S); B=(1-r)/l; X=B*(v-p); p=p+l*(X+rng.normal(size=M)); prof+=q**t*np.mean(X*(v-p)); S*=r
    if t==3: chk('simulated error ratio',abs(np.mean((v-p)**2)/S-1)<.01)
chk('simulated joint profit',abs(prof/Th(r,q)-1)<.01,f'{prof:.4f} vs {Th(r,q):.4f}')
# speed bound, random ratio paths below rho
q=.7; r1,_=root(1,q); mx=0
for rho in (.3,.5,r1):
    y=rng.random((200000,60))**rng.choice([.05,.3,1.],size=(200000,1))*rho; Sg=np.cumprod(np.c_[np.ones(len(y)),y],1)[:,:-1]
    mx=max(mx,((q**np.arange(1,61))*np.sqrt(y*(1-y)*Sg)).sum(1).max()/Th(rho,q))
chk('speed bound',mx<=1+1e-12,f'largest ratio {mx:.4f}')
# limits in high precision
mp.dps=40
def joint(kap,D):
    m=mpf(2)/(1+mpf(kap)); q=mp.exp(-D); f=lambda r:((m+1)*r-1)-q*r**mpf('1.5')*(1+(m-1)*r)
    lo,hi=1/(m+1),(1-mpf(10)**-25 if m<=mpf(4)/3 else None)
    if hi is None:   # increasing branch ends at the zero of Q_m
        a,b=-3*(m*m-1),4*m-6; hi=(-b-mp.sqrt(b*b-12*a))/(2*a)
    for _ in range(130):
        c=(lo+hi)/2
        if f(c)<0: lo=c
        else: hi=c
    r=lo; return mp.sqrt(2*D)*q*mp.sqrt(r*(1-r))/(1-q*mp.sqrt(r)), (1-q)*r/(1-q*r)
for kap in (.3,.5,.6,.8,1):
    lim=np.sqrt(max(2*kap-1,0))/kap; sh=max(2*kap-1,0)/(2*kap+1); a=[joint(kap,mpf(10)**-j) for j in (4,8)]
    # at weight 1/2 the profit vanishes slowly, like (nu Delta)^(1/4): test the rate, a factor 10 over four decades
    good=abs(a[0][0]/a[1][0]-10)<.5 if kap==.5 else abs(a[1][0]-lim)<2e-3
    chk(f'limit, weight {kap}',good and abs(a[1][1]-sh)<1e-3,f'profit {float(a[0][0]):.5f}, {float(a[1][0]):.5f} -> {lim:.5f}; share {float(a[0][1]):.5f}, {float(a[1][1]):.5f} -> {sh:.5f}')
ks=lambda z:(1-np.sqrt(1-4*z*z))/(4*z*z)
print('kappa*',[(z,round(float(ks(z)),4)) for z in (.1,.2,.3,.4,.5)])
lo,hi=mpf(0),mpf(1)
for _ in range(60):
    c=(lo+hi)/2; lo,hi=(c,hi) if joint(c,mpf(10)**-6)[0]<mpf('.6') else (lo,c)
chk('critical weight at z=0.3, nu*Delta=1e-6',abs(lo-ks(.3))<1e-3,f'{float(lo):.5f}')
# common owner: weight also at entry
from fractions import Fraction as Fr
l=lambda t:(t+2*t/(1+t*t)-1-t*t)/2; dl=lambda t:(1+2*(1-t*t)/(1+t*t)**2-2*t)/2
t=Fr(1429,2000); up=max(l(t)+dl(t)*(x-t) for x in (Fr(0),Fr(1)))
chk('exact: 0.0750 < max l < 0.0751',l(t)>Fr(750,10000) and up<Fr(751,10000),f'{float(l(t)):.6f}, tangent bound {float(up):.6f}')
chk('exact: factorisation',all(l(Fr(i,17))==(1-Fr(i,17))*(Fr(i,17)**3+2*Fr(i,17)-1)/(2*(1+Fr(i,17)**2)) for i in range(18)))
chk('t0 and kappa_0 > 0.602',Fr(4533,10000)**3+2*Fr(4533,10000)<1<Fr(4534,10000)**3+2*Fr(4534,10000) and (1+Fr(4533,10000)**2)/2>Fr(602,1000))
K=np.linspace(0,1,20001); f=lambda s:2*s/(1+s*s); sn=lambda n:np.sqrt(np.maximum(4*(K+(1-K)/n)-3,0))
d=lambda n:(K+(1-K)/n)*f(sn(n))-K*f(sn(n-1))
chk('d_n < 0.0655 (n=3), < 0.0501 (n>=4)',d(3).max()<.0655 and max(d(n).max() for n in range(4,40))<.0501,f'actual maxima {d(2).max():.5f} (n=2), {d(3).max():.5f} (n=3), {d(4).max():.5f} (n=4)')
print('     largest d_3 where d_2 < d_3:',round(float(d(3)[d(3)>d(2)].max()),5))
in_=K[d(2)>=.05]; print('     two enter at z=0.05 for weights',in_.min().round(4),'to',in_.max().round(4))
def Dn(n,kap,D):   # finite Delta, units of G_max
    q=np.exp(-D); J=lambda j:np.sqrt(2*D)*Th(rt(j/(1+(j-1)*kap),q),q); return (1+(n-1)*kap)/n*J(n)-kap*J(n-1)
def rt(m,q):
    a,b=-3*(m*m-1),4*m-6; hi=1-1e-13 if m<=4/3 else (-b-np.sqrt(b*b-12*a))/(2*a); lo=1/(m+1)
    for _ in range(100):
        c=(lo+hi)/2; lo,hi=(c,hi) if (m+1)*c-1<q*c**1.5*(1+(m-1)*c) else (lo,c)
    return lo
for D in (1e-3,1e-6):
    mx=[max(Dn(n,x,D) for x in np.linspace(0,1,401)) for n in (2,3,4)]; print(f'     nu*Delta={D:g}: max over weights of D_2, D_3, D_4 =',[round(float(x),5) for x in mx])
chk('finite Delta tends to the limit',abs(mx[0]-d(2).max())<3e-3)
chk('weight 1/2: profit ~ 2.632 (nu Delta)^(1/4)',abs(float(joint(.5,mpf(10)**-12)[0])*1e3/(2*2**.5*.75**.25)-1)<1e-2)
print('failures',bad)
raise SystemExit(1 if bad else 0)
