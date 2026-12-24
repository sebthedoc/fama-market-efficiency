"""Checks for the one-insider scalar bound (module np).
Part 1: exact polynomial identities (sympy). Part 2: exact rational constants.
Part 3: floating point tests on random three-batch states built from the primitive recursion.
The proof does not depend on this program.  Run: uv run --with sympy --with numpy python verify_np.py
"""
import sys
import numpy as np, sympy as sp
from multiprocessing import Pool
from fractions import Fraction as Fr
# Part 3 worker
def bis(f,lo,hi,n=200):          # f decreasing, vectorised
    lo=lo.copy();hi=hi.copy()
    for _ in range(n):
        mid=.5*(lo+hi); pos=f(mid)>0; lo=np.where(pos,mid,lo); hi=np.where(pos,hi,mid)
    return .5*(lo+hi)
def one(rep):
    tot=0; mn=np.inf; auto=0; big=0; worst=0; mE=np.inf; mA=np.inf; mB=np.inf; nA=nB=0
    rng=np.random.default_rng([20261224,rep])
    for _ in range(1):
        n=400000
        W=np.where(rng.random(n)<.5,.5*rng.random(n),10**(-3*rng.random(n))*.5); B=1-W
        # eta around w and above; P in (beta(1+eta),1); K from K0 upwards, dense at K0
        Et=np.where(rng.random(n)<.5, W*rng.random(n)**.3, W+(W/B-W)*rng.random(n))
        G=B*(1+Et); PP=1-(1-G)*np.where(rng.random(n)<.5,rng.random(n),10**(-6*rng.random(n)))
        K0=np.maximum(1,(1-Et)/B); Kmax=np.sqrt(Et*PP/(W*G))
        ok=(PP>G)&(PP<1)&(Kmax>K0)
        KK=K0+(Kmax-K0)*np.where(rng.random(n)<.5,rng.random(n),10**(-6*rng.random(n)))
        ee=KK**2*W*G/(Et*PP); xx=PP*(B-(1-Et)/KK)/(W*(PP-G))
        ok&=(ee<1)&(xx>0)&(W/B*(1+xx)<1)&(Et<1)&(KK>1)
        W,B,Et,G,PP,K0,KK,ee,xx=[a[ok] for a in (W,B,Et,G,PP,K0,KK,ee,xx)]
        q=np.maximum(ee,PP); q=q+(1-q)*np.where(rng.random(len(q))<.5,rng.random(len(q)),1-1e-9*rng.random(len(q)))
        al2=ee/q; vth=PP/q
        sel=1-vth>1e-9; W,B,Et,G,PP,K0,KK,ee,xx,q,al2,vth=[z[sel] for z in (W,B,Et,G,PP,K0,KK,ee,xx,q,al2,vth)]
        # primitive state with iota=1
        y=Et/(1+Et); ph=1-y; g1=1/(1-vth); g0=vth*g1/(al2*ph); r=Et*xx*ee/KK; chi=r*r*g0*ph**3/y
        psi=1-Et-r
        r1=np.sqrt(chi*W/g1)/B**1.5
        # forward map residual of the primitive recursion at y'=w
        res=np.abs(r1*B/(1-r1)/(q*vth*ph*r/psi)-1); keep=(res<1e-5)&(1-vth>1e-9)
        worst=max(worst,float(np.median(res)))
        g2=al2*B*g1+1; v2=al2*B*g1/g2; psi1=1-W/B-r1
        R=q*v2*B*r1/psi1; k=np.sqrt(chi/g2)
        yy=bis(lambda z:R*(1+z/(1-z))*np.maximum(1-k*np.sqrt(z)/(1-z)**1.5,0)-k*np.sqrt(z)/(1-z)**1.5,np.zeros_like(R),np.ones_like(R)-1e-12)
        r2=k*np.sqrt(yy)/(1-yy)**1.5
        K1=np.sqrt(ee*q*v2*W/(yy*(1-yy)))
        keep&=(KK-1>1e-7)
        tot+=keep.sum(); ratio=(K1-1)/(KK-1); mn=min(mn,float(ratio[keep].min())); big+=int((K1[keep]<=1).sum())
        # endpoint lemmas
        e00=K0**2*W*G/(Et*PP); x00=PP*(B-(1-Et)/K0)/(W*(PP-G)); m=e00**2*W*B/(e00*B+1-PP)
        c=W/B*e00*(1+x00)/(e00+x00); a=Et>=W; lo=c<.5
        mg=np.where(lo,(m-c*(1-c))/W**4,m-.25); a&=W>.02  # below .02 the difference is lost to rounding; see the factored test
        nA+=a.sum(); b_=(Et<W)&(W>.02); nB+=b_.sum(); mA=min(mA,float(mg[a].min())); mB=min(mB,float(mg[b_].min()))

    return tot,worst,mn,big,nA,mA,nB,mB

if __name__=='__main__':
    fails=0
    def check(name,ok,info=''):
        global fails
        fails+=(not ok); print(('PASS ' if ok else 'FAIL ')+name,info)

    # Part 1
    w,t,s,eta,P,K,e,x,c1=sp.symbols('w t s eta P K e x c1',positive=True)
    be=1-w; d=w**2*t*s; v=1-d; A=1-w*t; X=A-be*d
    Z=lambda q: sp.simplify(sp.together(q))==0
    g=1-w**2*t; et=w*A/be; Pp=g/v
    check('beta(1+eta)=g',Z(be*(1+et)-g))
    e0=w*be*(1+et)/(et*Pp); check('e0=v beta/A',Z(e0-v*be/A))
    x0=Pp*(be-(1-et))/(w*(Pp-be*(1+et))); check('x0=(eta-w)/(w delta)',Z(x0-(et-w)/(w*d)))
    c0=w/be*e0*(1+x0)/(e0+x0); check('c0=wv/X',Z(c0-w*v/X))
    m0=e0**2*w*be/(e0*be+1-Pp)
    check('m0 formula',Z(m0-v**3*be**3*w/(A*(v**2*be**2+A*w**2*t*(1-s)))))
    lhs=be*X**2-A*(X-w*v)
    check('left side of main inequality',Z(lhs-w**2*t*(A*(1-s+2*w*be*s)+be**3*w**2*t*s**2)))
    main=lhs-A**2*(X-w*v)*w**2*t*(1-s)/(v**2*be**2)
    check('m0-c0(1-c0) equals positive multiple of main',Z((m0-c0*(1-c0))-main*w*v/(X**2)*v**2*be**2/(A*(v**2*be**2+A*w**2*t*(1-s)))))
    check('bracket expansion',Z(A*(X-w*v)-v**2*be**2-(w*(1-2*t-w*(1-t-t**2))+d*(2*be**2-A*(1-2*w))-be**2*d**2)))
    check('constraint',Z((be*d-(et-w*v))-(w**2/be)*(be*(1-2*w)*t*s-(1-t))))
    p=1-w**2; H=e**2*be**3-(1-2*w)*(e*be+1-p/e)
    check('H(1)=w^3',Z(H.subs(e,1)-w**3)); check("H'(1)",Z(sp.diff(H,e).subs(e,1)+w*be*(1-4*w)))
    check('e0 P at eta=w',Z(((1-eta)**2*(1+eta)*w/(be*eta)).subs(eta,w)-p))
    E_=K**2*w*be*(1+eta)/(eta*P); X_=P*(be-(1-eta)/K)/(w*(P-be*(1+eta)))
    check('one-step identity',Z(1-eta-eta*E_*X_/K-K*(1-w*(1+X_))))

    # Part 2
    ch=lambda W:(15*W-1)/11
    f0=lambda W:W-Fr(11,9)*(1-2*W)**2-ch(W)**2
    f1=lambda W:W*(1-W)-Fr(11,9)*(1-2*W)**2-ch(W)**2/2
    T,Hf=Fr(1,3),Fr(1,2)
    check('constants, s=0',(f0(T),f0(Hf))==(Fr(640,9801),Fr(73,484)))
    check('constants, s=1',(f1(T),f1(Hf))==(Fr(199,9801),Fr(73,968)))
    J=lambda W,a:Fr(8,9)*a**3-(1-W)*a*a-a+1-W*W
    dJ=lambda W,a:Fr(8,3)*a*a-2*(1-W)*a-1
    check('J0 at (1/3,9/10)',J(T,Fr(9,10))==Fr(218,2250) and dJ(T,Fr(9,10))==-Fr(1,25))
    check('J0 at (1/2,5/6)',J(Hf,Fr(5,6))==Fr(163,1944) and dJ(Hf,Fr(5,6))==Fr(1,54))

    with Pool(3) as pool:
        res=pool.map(one,range(40))
    tot,worst=sum(z[0] for z in res),max(z[1] for z in res)
    mn=min(z[2] for z in res); big=sum(z[3] for z in res)
    nA=sum(z[4] for z in res); mA=min(z[5] for z in res); nB=sum(z[6] for z in res); mB=min(z[7] for z in res)
    print('three-batch states with K_t>1 tested:',tot,' median residual of the primitive recursion:',worst)
    check('persistence, primitive recursion',big==0,'min (K_{t+1}-1)/(K_t-1) = %.4f'%mn)
    check('endpoint K0=1',mA>0,'states %d, min scaled margin %.4g'%(nA,mA))
    check('endpoint K0>1',mB>0,'states %d, min scaled margin %.4g'%(nB,mB))
    # endpoint A on a grid of (w,t,s) under the constraint, and the failure without it
    WW,TT,SS=np.meshgrid(np.linspace(.0005,.4999,300),np.linspace(.5,1,201),np.linspace(1e-6,1-1e-6,201),indexing='ij')
    def grid(W,T,S):
        B=1-W;D=W*W*T*S;V=1-D;A_=1-W*T;X_=A_-B*D
        c=W*V/X_; N_=V*V*B*B+A_*W*W*T*(1-S); m=V**3*B**3*W/(A_*N_)
        # factored form of (m0-c0(1-c0))/w^4: bracket of the main inequality after division by w^2 t
        # and by w, using 1-A(X-wv)/(v beta)^2 = -[..]/(v beta)^2 with the exact expansion in the text
        br=(1-2*T-W*(1-T-T*T))+W*T*S*(2*B*B-A_*(1-2*W))-B*B*W**3*T*T*S*S
        main=T*(A_*(2*B*S-(1-S)*br/(V*V*B*B))+B**3*W*T*S*S)
        return c,m,(1-T)<B*(1-2*W)*T*S,main*V**3*B*B/(X_**2*A_*N_)
    c,m,con,f=grid(WW,TT,SS)
    big_=WW>.05
    check('grid: factored form agrees with direct difference for w>.05',float(np.abs((m-c*(1-c))/WW**4-f)[big_].max())<1e-8)
    check('grid: m0>c0(1-c0) for t>=1/2',bool((f>0).all()),'min of (m0-c0(1-c0))/w^4: %.4g on t>=1/2, %.4g on the constraint set'%(f.min(),f[con].min()))
    check('grid: c0>=1/2 implies m0>1/4',bool((m[con&(c>=.5)]>.25).all()),'min m0 = %.4f'%m[con&(c>=.5)].min())
    c,m,con,f=grid(np.array(.01),np.array(.25),np.array(1e-6))
    check('without psi_{t+1}>0 the endpoint inequality fails (w=.01,t=1/4,s~0)',bool(f<0) and bool(m<c*(1-c)) and not bool(con),'(m0-c0(1-c0))/w^4 = %.3f'%f)
    print('failures:',fails)
    sys.exit(fails>0)

