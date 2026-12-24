"""Floating-point checks for the section on principles. Prints FAIL lines and a count."""
import numpy as np
rng=np.random.default_rng(20261224); bad=0
def chk(name,ok,info=''):
    global bad
    bad+=0 if ok else 1; print('ok  ' if ok else 'FAIL',name,info)
psis={'prop':lambda x:.7*abs(x),'quad':lambda x:x*x/3,'mixed':lambda x:.4*abs(x)+x*x/5,
      'pow1.5':lambda x:abs(x)**1.5,'deadzone':lambda x:np.maximum(abs(x)-1,0)}
U=np.linspace(0,400,400001)
# 1. cost of the public part, random finite signal structures
w=-1e9
for _ in range(4000):
    n,m=rng.integers(2,7),rng.integers(1,5)
    P=rng.dirichlet(np.ones(n*m)*.4).reshape(m,n); x=rng.standard_t(2,size=(m,n))*3
    xh=(P*x).sum(1,keepdims=True)/P.sum(1,keepdims=True); y=x-xh
    for k,f in psis.items():
        w=max(w,(P*f(y/2)).sum()-(P*f(x)).sum())
    w=max(w,(P*psis['quad'](y)).sum()-(P*psis['quad'](x)).sum())
chk('E psi((x-xhat)/2) <= E psi(x), quadratic without 1/2',w<1e-9,f'max excess {w:.2e}')
# 2. conjugate, cut inequality and cap
def conj(f,q): return (U*q-f(U/2)).max()
Q=np.linspace(0,.3,31)
for k,f in psis.items():
    c=np.array([conj(f,q) for q in Q]); y=rng.normal(size=2000)*20
    v=max((yy*q-f(yy/2)-c[i]) for i,q in enumerate(Q) for yy in y[:300])
    chk('Fenchel cut '+k,v<1e-3 and (np.diff(c)>=-1e-12).all(),f'max {v:.1e}')
# cut error |alpha*(nu-N)-K(alpha*(v-N))|<=h
h=.35;wd=.03*h;m=h-wd/2;N=rng.normal(size=10**6)*3*h;nu=rng.normal(size=10**6)*3*h
al=rng.random(10**6);v=wd*np.round(nu/wd);z=al*(v-N);K=np.sign(z)*np.maximum(abs(z)-m,0)
chk('cut error <= h',abs(al*(nu-N)-K).max()<=h+1e-12,f'{abs(al*(nu-N)-K).max():.6f} vs {h}')
# 3. corollary for linear stationary profiles (noncentred form of the bound)
a,S,sz=.25,1.,1.; c0=sz*S**.5; g=rng.normal(size=200001); g=np.sort(np.r_[g,-g])
def supfirst(ph,h,B):
    t=np.r_[np.linspace(0,h*h,1500)]; val=np.array([ph(min(r**.5,h)) for r in t])
    # least concave majorant of t -> phi*(sqrt t) with constant tail, at B
    if B>=t[-1]: return val[-1]
    best=0.
    lo=t<=B; hi=t>B
    T1,T2=t[lo][:,None],t[hi][None]; V1,V2=val[lo][:,None],val[hi][None]
    return (V1+(V2-V1)*(B-T1)/(T2-T1)).max()
r=0; qtl=0
for k,f in psis.items():
    if k=='prop': hs=[.35]
    else: hs=[.2,.4]
    for h in hs:
        if not 8*a*h*h<=S: chk('hypothesis 8ah^2<=Sigma',False,f'h={h}')
        grid=np.linspace(0,h,60); tab=np.array([conj(f,q) for q in grid]); ph=lambda q:np.interp(q,grid,tab)
        for V in np.geomspace(1e-7,1.9,24):
            b=sz*np.sqrt(S-2*a*V)/V; Pi=b*V-f(b*np.sqrt(V)*g).mean()
            bound=supfirst(ph,h,4.01*V)+66*c0*V/h**2*np.log(np.e+2*h*h/V)
            r=max(r,Pi/bound)
        chk(f'corollary, linear profiles, {k}, h={h}',r<=1,f'largest surplus/bound so far {r:.4f}')
# constants in the proof
s=1/np.sqrt(32*6.5); e1=4*s*np.sqrt(.5)*np.exp(-(1.94**2-1)*6.5/2)
chk('sqrt q correction <= 1e-3',e1<1e-3,f'{e1:.1e}'); chk('(2+1e-3)^2<4.01',(2.001)**2<4.01)
Lu=6.5/(np.exp(6.5)-np.e)*131; chk('small L case, 131 uL>1',Lu>1,f'{Lu:.3f}')
# 4. norms: least committed and on-demand costs
x=rng.standard_t(5,size=20000); k=.1; T=np.geomspace(1e-2,1e3,20001)
com=((x**2).mean()/(2*T)+k*T).min(); od=np.minimum.reduce([x**2/(2*t)+k*t for t in np.geomspace(1e-5,1e3,2001)]).mean()
chk('committed = sqrt(2k)||x||_2',abs(com/np.sqrt(2*k*(x**2).mean())-1)<1e-5)
chk('on demand = sqrt(2k)||x||_1',abs(od/(np.sqrt(2*k)*abs(x).mean())-1)<1e-3)
# 5. independence markets
V0=S/(2*a); w_=lambda q:S/(a+np.sqrt(a*a+q*S)); V1=lambda k:(2*k*V0**2)**(1/3)
Fs=lambda k,s=sz:s*np.sqrt(S)*(1-(2*k/V0)**(1/3))**1.5
def mono(k,s):
    """best reply (gain b, capacity T chosen) to the price rule of the candidate, by brute force"""
    V=V1(k); lam=np.sqrt(S-2*a*V)/s; D=S+lam**2*s**2; b=np.linspace(1e-4,30,600001)
    U_=D/(2*(a+lam*b)); pay=b*(U_-np.sqrt(2*k*U_)); i=pay.argmax(); return b[i],pay[i],s*np.sqrt(S-2*a*V)/V
for s in (1.,.6):
    b,p,b0=mono(.1,s); chk(f'monopoly equilibrium, noise {s}',abs(b-b0)<1e-3 and abs(p-Fs(.1,s))<1e-6,f'gain {b:.4f}, surplus {p:.6f}')
b=.6*np.sqrt(S-2*a*V1(.1))/V1(.1)
chk('P1: published value, error 0 below the floor for finite rho',min(w_(r) for r in (0,1,100,1e6))>0 and abs(w_(0)-V0)<1e-12)
chk('remark: relabelled noise, floor with the wrong noise level',abs(w_(b*b/.36)-V1(.1))<1e-9 and V1(.1)<w_(b*b),f'V={V1(.1):.4f}, floor {w_(b*b):.4f}')
r_=(np.arange(10**6)+.5)/10**6; sh=(1-2/np.pi*np.arcsin(1-r_**2)).mean()
chk('P2: share for the two-point value',abs(sh-(1-4*(2**.5-1)/np.pi))<1e-6,f'{sh:.5f}, not 0.33333')
kp=.5*4*.1**3/V0**2; chk('P3: sponsored rent',V1(kp)<.2 and 4*a*kp<S,f'k={.1}, k\'={kp:.1e}, V={V1(kp):.4f} < 2k=0.2, trader surplus {Fs(kp):.4f}')
chk('P4: thresholds',Fs(.2/np.pi)>Fs(.1),f'on demand {Fs(.2/np.pi):.4f} > committed {Fs(.1):.4f}')
def pi1(q):
    lo,hi=.5,1.
    for _ in range(80):
        r=(lo+hi)/2; lo,hi=(r,hi) if 2*r-1<q*r**1.5 else (lo,r)
    return q*np.sqrt(r*(1-r))/(1-q*np.sqrt(r))
D=1/64; p1=pi1(np.exp(-D))*np.sqrt(D); chk('P5: half of the monopoly profit is positive at Delta=1/64',p1>0,f'pi_1/2={p1/2:.4f} (G_max={.5**.5:.4f}); pi_2 is taken from the published tables')
# 6. additions to the frontier section
T=2.; wT=w_(T*T); cT=np.sqrt(S-2*a*wT); chk('x=Te: error w, surplus Tw/2',abs(cT-T*wT)<1e-12 and abs(cT-cT**2/(2*T*wT)-T*wT/2)<1e-12)
Vm=V1(.1); chk('stationary costate gives V^3=2kV0^2',abs(np.sqrt(.2/Vm)*S/(2*a*Vm)-1)<1e-12)
u=(np.arange(400000)+.5)/400000
for th in (.02,-.02,.1):   # envelope of the lot: speed proportional to e^{-t}/(1+th e^{-t}), nu=1
    f=u/(1+th*u); I1=(f*f/u).mean(); I2=(f*f).mean(); J=f.mean(); z=2**.5*J/I1**.5; d=abs(1-I2/I1-1/3)
    bd=2**.5/3*z*np.sqrt(1-z*z)+2/3*(1-z*z); chk(f'one-third bound on the envelope, th={th}',d<=bd,f'exact/bound {d/bd:.4f}, (1-z)/(9 d^2/4) {(1-z)/(2.25*d*d):.4f}')
S0,D_,sg=1.3,1e-6,.8; h_=D_*.5; mm=sg*np.sqrt(D_*h_*(S0-h_)/S0)/D_; chk('batch bound tends to the left half',abs(mm**2-sg**2*.5)<1e-6)
# charged lot (nu=S0=noise=1): solvent linear paths leave a share of at least 1-4T^2
rg=np.random.default_rng(3); tt=np.linspace(0,30,6001); dt=tt[1]; worst=9; ns=0
for T_ in (.1,.25,.4):
    lev=np.exp(rg.uniform(-4,2,(3000,1)))*np.exp(.6*np.cumsum(rg.normal(size=(3000,60)),1)/8); be=np.repeat(lev,101,axis=1)[:,:6001]
    be=np.where(tt[None]<rg.uniform(.05,30,(3000,1)),be,0)
    Sv=1/(1+np.cumsum(be**2,1)*dt); Sv=np.c_[np.ones(3000),Sv[:,:-1]]; ex=np.exp(-tt)
    prof=((be*Sv-be**2*Sv/(2*T_))*ex).sum(1)*dt; share=(Sv*ex).sum(1)*dt; ok_=prof>=0; ns+=ok_.sum(); worst=min(worst,(share[ok_]-(1-4*T_**2)).min())
chk('charged lot: share >= 1-4T^2 for solvent paths',worst>-2e-2,f'{ns} solvent paths, least margin {worst:.4f}')
print('failures',bad)
raise SystemExit(1 if bad else 0)
