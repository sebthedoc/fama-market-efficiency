"""Certificates for the module on uniqueness at a given rent (label prefix uq, file uniqueness_rent.tex).
S1-S10: symbolic identities and polynomials with nonnegative coefficients (sympy, exact).
I1-I4: the step inequality, by branch and bound in interval arithmetic. Every floating-point operation is
followed by one step of outward rounding (nextafter), so a positive lower bound on a box is a proof on that box.
Boxes on which one of the stated constraints fails everywhere are discarded.
Variables: n, nu=1/N (a real number), eta=n nu, psi, r=1-eta-psi, s=(1+n)psi, v=vartheta_{t+1}; bound: r F/y.
Usage: uq_rent_certificates.py [workers]"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys,time
import numpy as np, sympy as sp
from multiprocessing import Pool
np.seterr(over='ignore',invalid='ignore',divide='ignore')
kS=.5; AV=9.     # storage constant and barrier constant for N=2
dn=lambda x:np.nextafter(x,-np.inf); up=lambda x:np.nextafter(x,np.inf)
class I:
    __array_priority__=100
    def __init__(s,lo,hi=None): s.lo=np.asarray(lo,float); s.hi=s.lo if hi is None else np.asarray(hi,float)
    def __add__(a,b): b=iv(b); return I(dn(a.lo+b.lo),up(a.hi+b.hi))
    __radd__=__add__
    def __neg__(a): return I(-a.hi,-a.lo)
    def __sub__(a,b): return a+(-iv(b))
    def __rsub__(a,b): return iv(b)+(-a)
    def __mul__(a,b):
        b=iv(b); p=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi]
        p=[np.where(np.isnan(x),0.,x) for x in p]     # 0*inf from a zero endpoint
        return I(dn(np.minimum.reduce(p)),up(np.maximum.reduce(p)))
    __rmul__=__mul__
    def inv(a):       # only for a>0; lower end 0 gives +inf
        assert np.all(a.lo>=-1e-300)   # callers divide by quantities that are positive; rounding may leave -tiny
        a=I(np.maximum(a.lo,0.),a.hi)
        with np.errstate(divide='ignore'): return I(np.maximum(dn(1/a.hi),0),up(1/a.lo))
    def __truediv__(a,b): return a*iv(b).inv()
    def __rtruediv__(a,b): return iv(b)*a.inv()
    def sq(a):
        m=np.where((a.lo<=0)&(a.hi>=0),0,np.minimum(np.abs(a.lo),np.abs(a.hi))); M=np.maximum(np.abs(a.lo),np.abs(a.hi))
        return I(np.maximum(dn(m*m),0),up(M*M))
    def clip(a,lo=None,hi=None):      # projection to [lo,hi]: an enclosure for a quantity known to lie there, also if a misses [lo,hi]
        l,h=a.lo,a.hi
        if lo is not None: l=np.maximum(l,lo);h=np.maximum(h,lo)
        if hi is not None: l=np.minimum(l,hi);h=np.minimum(h,hi)
        return I(l,h)
def iv(x): return x if isinstance(x,I) else I(x)
def imin(a,b): b=iv(b); return I(np.minimum(a.lo,b.lo),np.minimum(a.hi,b.hi))
def root(G,ylo,yhi):
    """upper bound for mu with mu(1+y(mu-1))^2<=G, verified in interval arithmetic"""
    lo=np.zeros_like(G);hi=np.minimum(np.maximum(G,1.),1e6); yy=lambda m:np.where(m>1,ylo,yhi)
    for _ in range(45):
        m=(lo+hi)/2; g=m*(1+yy(m)*(m-1))**2; lo=np.where(g<G,m,lo);hi=np.where(g<G,hi,m)
    hi=hi*(1+1e-12)+1e-300; ok=(I(hi)*(1+I(yy(hi))*(I(hi)-1)).clip(0).sq()).lo>=G
    return np.where(ok,hi,np.inf)
def geom(chart,b):
    if chart=='A':     # b0:n b1:nu b2:p=psi/(1-eta)
        n=I(b[0],b[1]); nu=I(b[2],b[3]); phi=1/(1+n); y=I(np.maximum(dn(b[0]/up(1+b[0])),0),up(b[1]/dn(1+b[1]))); eta=(n*nu).clip(0,1); p=I(b[4],b[5])
        u=(1-eta).clip(0); psi=(u*p).clip(0); s=(psi*(1+n)).clip(0); r=(u*(1-p)).clip(0,1); S2=(1/(1-p).clip(0)).hi; out=(n*nu).lo>=1
    else:              # b0:phi b1:eta b2:s=psi(1+n)
        phi=I(b[0],b[1]); eta=I(b[2],b[3]); y=(1-phi); nu=(eta*phi/y).clip(0); s=I(b[4],b[5]); n=None
        psi=(phi*s).clip(0); r=1-eta-psi; out=r.hi<=0; r=I(np.clip(r.lo,0,1),np.clip(r.hi,0,1)); S2=((1-eta).clip(0)/r).hi
    return n,nu,phi,y,eta,psi,s,r,S2,out
# low_desc and low_desc2 use n' <= N n and (1+n) psi <= 2 (Lemma uq:lem:stepbound): 1-nu mu is cut at 0, and s <= 2 in chart B
def low_desc(chart,b,numax):
    n,nu,phi,y,eta,psi,s,r,S2,bad=geom(chart,b); v=I(b[6],b[7]); c=1-nu; h=nu+eta
    bad=bad|(nu.lo>numax)
    if chart=='B': nu=nu.clip(0,numax)
    e1=np.minimum((eta+psi).hi,1.); mu=(1/eta).hi; k=imin(phi/v,I(1.)); opr=(1-r).clip(0)
    mu=np.minimum(mu,np.maximum(1.,root(up(up(S2*S2)*k.hi),y.lo,y.hi)))
    for _ in range(4):
        S=(1/(r+s*(1/(v*I(up(1+e1)))))).hi
        bad=bad|(S<1); mu=np.minimum(mu,root(up(up(S*S)*k.hi),y.lo,y.hi))
        x=up(eta.hi*mu); e1=np.minimum(e1,np.where(np.isnan(x),1.,x))
        a2=np.maximum((1-nu*I(mu)).lo,0.); a2=np.where(np.isnan(a2),0.,a2)
        bad=bad|((opr*((1-v).clip(0)+v*y*I(a2))).lo>eta.hi)|((opr*v*phi*I(a2)).lo>nu.hi)
    M=I(mu); z=1+y*(M-1); em=(eta*M).clip(0,1)
    FA=h.sq()-c*h*s/(1+eta)+1-2*nu-eta-c*c*r/4
    br=(h+c/2+c*c*y/4)*(1+v)*r-2*psi+h*s/(1+eta)
    q=((1-v).clip(0)/y).clip(0,(nu*(1/phi)/opr).hi)
    P=s*(2*nu+em+eta+eta*em-nu*nu)/((1+em)*(1+eta))+v*r*(h*(z+1)+c/2+c*c/4)
    f=(FA+q*br-v*(M-1)*P).lo
    return bad,np.where(np.isnan(f),-np.inf,f)
def solve(a):
    low,chart,box,numax,dmax=a; low=globals()[low]; b=np.array(box,float)[:,None]; w0=np.array([box[2*i+1]-box[2*i] for i in range(4)])[:,None]; w0=np.maximum(w0,1e-9)
    tot=0;fmin=np.inf;nb=0
    for d in range(dmax):
        tot+=b.shape[1]; R=[]
        for i in range(0,b.shape[1],200000):
            bad,f=low(chart,b[:,i:i+200000],numax); g=~bad&(f>0); nb+=bad.sum(); R.append(bad|g)
            if g.any(): fmin=min(fmin,f[g].min())
        b=b[:,~np.concatenate(R)]
        if b.shape[1]==0: return True,d,tot,int(nb),float(fmin),None
        if b.shape[1]>1.5e6 or d==dmax-1: break
        w=(b[1::2]-b[0::2])/w0; j=w.argmax(0); k=np.arange(b.shape[1]); mid=(b[2*j,k]+b[2*j+1,k])/2
        l=b.copy();h=b.copy(); l[2*j+1,k]=mid; h[2*j,k]=mid; b=np.concatenate([l,h],1)
    return False,d,tot,int(nb),float(fmin),b
def low_desc2(chart,b,numax):     # N=2 only, chart A with n in b0,b1; nu fixed
    b=b.copy(); n,nu,phi,y,eta,psi,s,r,S2,bad=geom('A',b); bad=bad|((b[1]<=.02)&(r.hi<=.3)); v=I(b[6],b[7]); c=I(.5); h=nu+eta
    small=b[1]<=.125                                     # boxes are cut at n=1/8
    if small.any(): bad=bad|(small&((AV*(1-v).clip(0)*(1-2*r)).lo>(n*r).hi))
    e1=np.minimum((eta+psi).hi,1.); mu=(1/eta).hi; kp=imin(phi/v,I(1.)); opr=(1-r).clip(0)
    mu=np.minimum(mu,np.maximum(1.,root(up(up(S2*S2)*kp.hi),y.lo,y.hi)))
    for _ in range(4):
        S=(1/(r+s*(1/(v*I(up(1+e1)))))).hi
        bad=bad|(S<1); mu=np.minimum(mu,root(up(up(S*S)*kp.hi),y.lo,y.hi))
        x=up(eta.hi*mu); e1=np.minimum(e1,np.where(np.isnan(x),1.,x))
        a2=np.maximum((1-nu*I(mu)).lo,0.); a2=np.where(np.isnan(a2),0.,a2)
        bad=bad|((opr*((1-v).clip(0)+v*y*I(a2))).lo>eta.hi)|((opr*v*phi*I(a2)).lo>nu.hi)
    M=I(mu); z=1+y*(M-1); em=(eta*M).clip(0,1)
    FA=h.sq()-c*h*s/(1+eta)+1-2*nu-eta-c*c*r/4
    br=(h+c/2+c*c*y/4)*(1+v)*r-2*psi+h*s/(1+eta)
    qh=(nu*(1/phi)/opr).hi; pos=(1-2*r).lo>0
    qV=((1+n)*r/(AV*I(np.maximum((1-2*r).lo,1e-300),np.maximum((1-2*r).hi,1e-300)))).hi; qh=np.where(small&pos,np.minimum(qh,qV),qh)
    q=((1-v).clip(0)/y).clip(0,qh)
    P=s*(2*nu+em+eta+eta*em-nu*nu)/((1+em)*(1+eta))+v*r*(h*(z+1)+c/2+c*c/4)
    ex=kS-v*kS*M*(s/(1+em)+v*r)-kS*kS*y*((I(1.)/(r*(1-c/2)+h+c*phi+kS*y)).clip(0,(n/opr).hi))
    f=(FA+q*br-v*(M-1)*P+ex).lo
    return bad,np.where(np.isnan(f),-np.inf,f)
def low_asc(chart,b,numax):   # ascending, chart A, any nu
    n,nu,phi,y,eta,psi,s,r,S2,bad=geom('A',b); v=I(b[6],b[7]); c=1-nu; h=nu+eta; th=(1+eta)*phi
    bad=bad|(v.lo>phi.hi); v=I(np.minimum(v.lo,phi.hi),np.minimum(v.hi,phi.hi))
    # psi<=phi*theta*(1-r)   <=>  (1-r)(1-phi*theta)<=eta ; 1-phi*theta=y(2-nu+n)/(1+n); divided by n
    opr=(1-r).clip(0); bad=bad|((opr*(2-nu+n)*phi*phi).lo>nu.hi)
    e1=np.minimum((1-I(np.zeros_like(b[0]))).hi,1.); mu=(1/eta).hi; T0=np.full_like(e1,np.inf)
    for _ in range(5):
        S=np.minimum((1/(r+s*(1/(v*I(up(1+e1)))))).hi,1.); s2=up(S*S)
        mu=np.minimum(mu,root((I(s2)*phi/v).hi,y.lo,y.hi)); x=up(eta.hi*mu); e1=np.minimum(e1,np.where(np.isnan(x),1.,x))
        T0=np.fmin(T0,np.fmin(np.maximum((I(s2)*phi-v).hi,0.),(v*(I(mu)-1)).hi))
    em=I(np.zeros_like(e1),e1)
    FA=h.sq()-c*h*s/(1+eta)+1-2*nu-eta-c*c*r/4
    br=(h+c/2+c*c*y/4)*(1+v)*r-2*psi+h*s/(1+eta)
    if np.all(b[2]==.5) and np.all(b[1]<=1):      # N=2: br >= n*beta(n)+v*E*r from the bound on 1-r
        L=(n*((18+12*n-13*n.sq()-8*n*n.sq())/(16*(1+n)*(3+2*n)))+v*(h+c/2+c*c*y/4)*r).lo; L=np.maximum(L,0.); br=I(np.maximum(br.lo,L),np.maximum(br.hi,L))
    q=((1-v).clip(0)/y); q=I(np.maximum(q.lo,1.),np.maximum(q.hi,1.))
    t=I(np.maximum(T0,0.))      # n' is replaced by max(n',n): F decreases in n', so the subtracted term is at least 0
    P=s*(2*nu+eta-nu*nu+em*(1+eta))/((1+em)*(1+eta))+v*r*(2*h+c/2+c*c/4)+(r*h*y*t).clip(0)
    f=(FA+q*br-t*P).lo
    return bad,np.where(np.isnan(f),-np.inf,f)
def corner(b):     # r F/y >= r Fr + n Fn, a lower bound (S10); lam bounds (1-n'/n)/n from below, with v=1 as the worst case for n'
    n=I(b[0],b[1]); r=I(b[2],b[3]); phi=1/(1+n); y=I(np.maximum(dn(b[0]/up(1+b[0])),0),up(b[1]/dn(1+b[1])))
    e=n/2; h=(1+n)/2; s=(1+n)*(1-e-r); omK=(1+n).sq()/(2+n); K=1-omK
    q=I(np.zeros_like(b[0]),((1+n)/(9*(1-2*r))).hi); v=(1-y*r*q)
    k1=(n+r)/(2+n); lam=((phi-2*k1+n*k1.sq())/((1+2*y)*(1-n*k1).sq())); lam=I(np.maximum(lam.lo,0),np.ones_like(b[0]))
    lam=I(lam.lo,lam.lo)      # any valid lower bound for (1-mu)/n may be used
    mu=1-n*lam; em=e*mu; z=1-y*n*lam
    br=(h+.25+y/16)*(1+v)*r-2*(1-e-r)+h*s/(1+e)
    P=s*(1+em+e+e*em-.25)/((1+em)*(1+e))+v*r*(h*(z+1)+.25+I(1.)/16)
    Fr=omK/2-I(1.)/16+q*br
    Fn=-K/2+v*lam*P+kS*(lam+mu*(k1-e*lam*s/((1+e)*(1+em))))-kS*kS*y/(1-r)
    return Fr.lo,Fn.lo

def symbolic():
    s=sp; n,N,r,v,m,G,G1,u,w,rho,X1,M,e=s.symbols('n N r v m G G1 u w rho X1 M e',positive=True)
    c=1-1/N;nu=1/N;p=1/(1+n);y=n*p;eta=n/N;th=(1+eta)*p;psi=1-eta-r;X=1/r-1;R=r/psi;Rm=r/(1-r);h=(1+n)/N
    E=1/(2*n);p0=(1+n)/(N*psi);q0=2-(1+n)/(N+n);P=E+R*(1+E)+p0;Q=E+Rm*(1+E)+q0;c0=Q-(1-Rm)/2
    z=lambda x:s.simplify(s.together(x))==0; out=[]
    a=1+X/n+(1+X)*(1+2*n)/N;b=c/2+(1+X)*(eta-c*p)
    D=u+w;U1=2*P*u-(1-R)*D-R+(1-rho*R)*v*D+rho*R
    tot=(y-u)+D*(U1/R-rho*v*G1*D-rho)-th*w*(2*c0*X*u-G*w-1); beta=1-(1-v)/R-v*rho*(1+G1)
    sq=y*(1-u/y-c*w/2)**2+(beta+a)*u**2+2*(beta+b)*u*w+(beta+th*G-c*c*y/4)*w**2
    out.append(('S1 step form equals square plus remainder',z(tot-sq)))
    K=1-(1+n)**2/(N+n);ze=(1-eta)*(1+X)-1;Km=1-(1+m)**2/(N+m);en=lambda x:(1+x)*((1+x)/N+c/2+c*c*x/(1+x)/4)
    Gb=lambda n_,X_:(c/2+(1+X_)*(n_/N-c/(1+n_))+c*c*n_/(1+n_)/4)/((1+n_/N)/(1+n_))
    rr=ze/X1;t=rr/(p*(1+m/N)); Fs=lambda mm,vv,tt:1+c/2-th*K*(1+X)-ze+vv*(1+1-(1+mm)**2/(N+mm))*ze-vv*tt*p*en(mm)
    out.append(('S2 1+b-rho(...) equals F',z(1+b-rr*((1-v)*X1+v*(1+Gb(m,X1)))-Fs(m,v,t))))
    S_=(1+n)*psi;FA=h**2-c*h*S_/(1+eta)+1-2*nu-eta-c*c*r/4;br=(h+c/2+c*c*y/4)*(1+v)*r-2*psi+h*S_/(1+eta)
    em=m/N;mu=m/n;zz=(1+m)*p;T=v*(mu-1)*(S_*(2*nu+em+eta+eta*em-nu**2)/((1+em)*(1+eta))+v*r*(h*(zz+1)+c/2+c*c/4))
    out.append(('S3 decomposition of r F/y used in I1-I4',z(Fs(m,v,v)*r/y-(FA+(1-v)/y*br-T))))
    k=s.symbols('k',positive=True); g=k*y*(1+X); ab=1-c/2+X/n+(1+X)*(h+c*p)
    out.append(('S4 a-b, and extra terms for N=2',z(a-b-ab) and z((g-v*k*m/(1+em)*(ze+v*p*(1+em))-g*g/(ab+g))*r/y
        -(k-v*k*mu*(S_/(1+em)+v*r)-k*k*y*n/((1-r)+n*(r*(1-c/2)+h+c*p+k*y))))))
    f1=n*(1+n)**2/(1+n*nu);brk=2*(1-nu)+(1-2*nu)*n-nu*n**2;TT=eta/(1-eta-p*th)
    ok=z(TT-nu*(1+n)**2/brk) and z(1+TT-(2-nu+n)/brk) and z(f1/TT-n*brk/(nu*(1+nu*n)))
    ok&=s.expand(2*brk-(1+n)*s.diff(brk,n)-(3-2*nu+n))==0 and s.expand(2*brk-(2-nu+n)*s.diff(brk,n)-(2+nu-2*nu**2+n*(1+2*nu-2*nu**2)))==0
    out.append(('S5 lower barrier for r: T, H and their monotonicity',ok))
    q=s.symbols('q'); L=r*(1+c/2)-(c*p-eta)-psi*(1+p*(1-K))+v*(2*psi-p**2*en(n)*r); r0=(1-eta-p*th)/(1-p*th)
    ok=True;cnt=0
    for rv in (r0,1-eta):
        for vv in (0,p):
            num,den=s.fraction(s.together(L.subs({r:rv,v:vv}))); num=s.expand(num); den=s.factor(den)
            if den.subs({n:1,N:3})<0: num=-num;den=-den
            d=s.Poly(num,n).degree(); co=s.Poly(s.expand(s.simplify(num.subs(n,N*q/(1+q))*(1+q)**d).subs(N,3+M)),q,M).coeffs()
            dc=s.Poly(s.expand(den),n,N); dd=s.Poly(s.expand(s.expand(den).subs(N,3+M)),n,M).coeffs()
            ok&=min(co)>=0 and max(co)>0 and min(dd)>0; cnt+=len(co)
    out.append(('S6 ascending, N>=3: four polynomials, %d coefficients, none negative'%cnt,ok))
    two={N:2}; P0=(1-n**2/2)*p**2; ok=z(((1-eta-p*th)/n-P0).subs(two))
    d=s.numer(s.together((4*P0*th*(9+n)-(y*th+9-9*p/2)**2).subs(two)));dg=s.degree(d,n)
    co=s.Poly(s.expand(s.simplify(d.subs(n,q/(8*(1+q)))*(1+q)**dg)),q).all_coeffs()
    out.append(('S7 N=2: discriminant of the barrier step negative on [0,1/8]',ok and min(co)>0))
    B=2-h*(1+n)/(1+eta);EE=h+c/2+c*c*y/4;R1=nu*(1+n)**2/(2-nu+n)
    bet=(18+12*n-13*n**2-8*n**3)/(16*(1+n)*(3+2*n)); ok=z(((EE+eta*B-R1*(EE+B))/n-bet).subs(two)) and z(br.subs(v,0)-(EE-(1-r)*(EE+B)+eta*B))
    out.append(('S8 N=2, ascending: lower bound for the bracket',ok))
    # corner certificate I3: exact r F/y (N=2, 1-v=y r q, n'=n(1-n la)) minus the bound r Fr+n Fn
    la,qh,vv,ks=s.symbols('la qh vv ks',positive=True); H=(1+n)/2;ee=n/2;Sg=(1+n)*(1-ee-r);oK=(1+n)**2/(2+n);KK=1-oK;yy=n/(1+n);pp=1/(1+n)
    muu=1-n*la;emm=ee*muu;zz2=1-yy*n*la;k1=(n+r)/(2+n);cc=s.Rational(1,2)
    BB=(H+cc/2+cc**2*yy/4)*(1+vv)*r-2*(1-ee-r)+H*Sg/(1+ee)
    PP2=Sg*(1+emm+ee+ee*emm-cc**2)/((1+emm)*(1+ee))+vv*r*(H*(zz2+1)+cc/2+cc**2/4)
    FA2=H**2-cc*H*Sg/(1+ee)+1-1-ee-cc**2*r/4; den=(1-r)+n*(r*(1-cc/2)+H+cc*pp+ks*yy)
    exact=FA2+r*qh*BB-vv*(muu-1)*PP2+ks-vv*ks*muu*(Sg/(1+emm)+vv*r)-ks**2*yy*n/den
    Fr=oK/2-s.Rational(1,16)+qh*BB; Fn=vv*la*PP2-KK/2+ks*(la+muu*(k1-ee*la*Sg/((1+ee)*(1+emm))))-ks**2*yy/(1-r)
    gap=ks*muu*((1-vv)*Sg/(1+emm)+(1-vv**2)*r)+ks**2*yy*n*(1/(1-r)-1/den)      # both terms >= 0 for 0<=v<=1, 0<=muu
    out.append(('S10 corner: exact minus bound = two nonnegative terms',z(exact-r*Fr-n*Fn-gap)))
    # N=1
    A1=2-(X-n*(1+X))+X/n+(1+X)*(1+2*n);B1=1-(X-n*(1+X))+n*(1+X);C1=1+n/r
    ok=z(n*r*r*(A1*C1-B1**2-(A1+C1-2*B1))-n*(r*(1-n-r)+n*(4-n-r))) and z(A1+C1-2*B1-(1+2*n-r)/(n*r))
    ok&=z((a-A1+1-(X-n*(1+X))).subs(N,1)) and z((b-B1+1-(X-n*(1+X))).subs(N,1))
    out.append(('S9 N=1: remainder and its slack',ok))
    return out

def corner_run():
    g=np.linspace(0,.02,41);h=np.linspace(0,.3,121); a,c=[x.ravel() for x in np.meshgrid(np.arange(40),np.arange(120))]
    fr,fn=corner(np.array([g[a],g[a+1],h[c],h[c+1]])); return bool(fr.min()>0 and fn.min()>0),0,len(a),0,float(min(fr.min(),fn.min())),None
def task(j): return corner_run() if j=='corner' else solve(j)
def main():
    W=int(sys.argv[1]) if len(sys.argv)>1 else 5; t=time.time(); nm=float(np.nextafter(1/3,1)); fail=0
    J=[('I1 descending, N>=3',[('low_desc','A',(a,b,0,nm,0,1,0,1),nm,40) for a,b in ((0,.1),(.1,.5),(.5,1),(1,2),(2,3))]+
                              [('low_desc','B',(0,.25,a,b,0,2,0,1),nm,40) for a,b in ((0,.1),(.1,.3),(.3,.6),(.6,.9),(.9,1))]),
       ('I2 descending, N=2, outside the corner',[('low_desc2','A',(a,b,.5,.5,0,1,0,1),.5,40) for a,b in ((0,.02),(.02,.125),(.125,.3),(.3,.6),(.6,.9),(.9,1.2),(1.2,1.5),(1.5,2))]),
       ('I3 descending, N=2, corner n<=1/50, r<=3/10',['corner']),
       ('I4 ascending, N=2',[('low_asc','A',(a,b,.5,.5,0,1,0,1),.5,40) for a,b in ((0,.02),(.02,.1),(.1,.3),(.3,.6),(.6,1),(1,1.5),(1.5,2))])]
    # self-test: without the barrier the N=2 inequality is false, so the method must not certify it
    global AV
    with Pool(W) as p:
        sy=p.apply_async(symbolic); rs=[(nme,p.map_async(task,js,chunksize=1)) for nme,js in J]; neg=p.apply_async(negative)
        for nme,r in rs:
            o=r.get(); ok=all(x[0] for x in o); fail+=not ok
            print('%-52s %s  boxes %d, discarded by constraints %d, depth %d, smallest certified bound %.2g'%(nme,'PASS' if ok else 'FAIL',sum(x[2] for x in o),sum(x[3] for x in o),max(x[1] for x in o),min(x[4] for x in o)))
        ok=neg.get(); fail+=not ok; print('%-52s %s'%('I0 self-test: false statement is not certified','PASS' if ok else 'FAIL'))
        for nme,ok in sy.get(): fail+=not ok; print('%-75s %s'%(nme,'PASS' if ok else 'FAIL'))
    print('failures: %d   (%.0f s)'%(fail,time.time()-t))
def negative():
    """N=2 with the storage function of N>=3 on 0.3<=n<=0.6: the inequality fails at some admissible steps."""
    return not solve(('low_desc','A',(.3,.6,.5,.5,0,1,0,1),.5,16))[0]
if __name__=='__main__': main()
