"""Certificates for appendix CH of the core text, units h=1. Score -psi, psi''=min(1,exp(-L+l|u|)), l=L-1+exp(-L), u1=L/l; psi'(u)=u-1 for u>=u1.
Line (L,A,B): for every mean m in [0,1] some rho with psi''(x)+rho psi'(x) <= A+B(x-m)^2 for all x. Then E psi''(X)<=A+B Var X if E psi'(X)=0.
Search in floating point; proof in interval arithmetic (outward rounded doubles, exp padded by 8 ulp)."""
import numpy as np
from scipy.optimize import minimize
from multiprocessing import Pool
def par(L): l=L-1+np.exp(-L); return l,L/l
def grid(L,n):
    l,u1=par(L); x=np.concatenate([np.linspace(-u1,u1,n),np.linspace(u1,u1+12,n//2)[1:],-np.linspace(u1,u1+12,n//2)[1:]]); a=np.abs(x)
    return x,np.where(a<u1,np.exp(-L)*np.expm1(l*np.minimum(a,u1))/l,a-1)*np.sign(x),np.minimum(1,np.exp(-L+l*np.minimum(a,u1)))
def best(L,B,ms,n=500,it=45):
    x,d1,d2=grid(L,n); base=d2-B*(x-ms[:,None])**2; lo=np.full(len(ms),-80.);hi=-lo;g=(5**.5-1)/2
    F=lambda r:(base+r[:,None]*d1).max(1); c=hi-g*(hi-lo);d=lo+g*(hi-lo);fc=F(c);fd=F(d)
    for _ in range(it):
        s=fc<fd; hi=np.where(s,d,hi);lo=np.where(s,lo,c); c=hi-g*(hi-lo);d=lo+g*(hi-lo);fc=F(c);fd=F(d)
    r=(lo+hi)/2; return r,F(r)
def search(V):
    ms=np.linspace(0,1,41); f=lambda p:best(np.exp(p[0]),np.exp(p[1]),ms)[1].max()+np.exp(p[1])*V
    L0=max(np.log(1+3/V),.6); r=min((minimize(f,[np.log(L0*c),np.log(b)],method='Nelder-Mead',options=dict(maxiter=110,xatol=1e-3,fatol=1e-6)) for c,b in ((1,.25*L0/(1+V)**1.5),(.8,.12*L0/(1+V)))),key=lambda r:r.fun)
    L,B=map(lambda z:float('%.4g'%np.exp(z)),r.x); return V,L,B
# --- intervals
dn=lambda x:np.nextafter(x,-np.inf); up=lambda x:np.nextafter(x,np.inf)
class J:
    def __init__(s,lo,hi=None): s.lo=np.asarray(lo,float); s.hi=s.lo if hi is None else np.asarray(hi,float)
    def __add__(s,o): o=o if isinstance(o,J) else J(o); return J(dn(s.lo+o.lo),up(s.hi+o.hi))
    __radd__=__add__
    def __neg__(s): return J(-s.hi,-s.lo)
    def __sub__(s,o): return s+(-(o if isinstance(o,J) else J(o)))
    def __rsub__(s,o): return J(o)-s
    def __mul__(s,o):
        o=o if isinstance(o,J) else J(o); p=[s.lo*o.lo,s.lo*o.hi,s.hi*o.lo,s.hi*o.hi]; return J(dn(np.minimum.reduce(p)),up(np.maximum.reduce(p)))
    __rmul__=__mul__
    def inv(s): assert np.all(s.lo>0); return J(dn(1/s.hi),up(1/s.lo))
    def sq(s): a=np.where((s.lo<=0)&(s.hi>=0),0,np.minimum(abs(s.lo),abs(s.hi))); b=np.maximum(abs(s.lo),abs(s.hi)); return J(np.maximum(dn(a*a),0),up(b*b))
    def exp(s): return J(np.exp(s.lo)*(1-2e-15),np.exp(s.hi)*(1+2e-15))
    def abs(s): return J(np.where((s.lo<=0)&(s.hi>=0),0,np.minimum(abs(s.lo),abs(s.hi))),np.maximum(abs(s.lo),abs(s.hi)))
def certify(a,M=4000,n=2400):
    V,L,B=a; e=np.linspace(0,1,M+1); mid=(e[1:]+e[:-1])/2; rho,_=best(L,B,mid,n=700); eL=(-J(L)).exp(); l=J(L)-1+eL; u1=J(L)*l.inv(); m=J(e[:-1,None],e[1:,None]); r=J(rho[:,None])
    U=float(up(u1.hi)); xs=np.linspace(0,U,n+1); w=float(up(np.max(np.diff(xs)))); top=np.full(M,-np.inf)
    for s in (1,-1):                       # middle, |x|<=u1: value at cell ends + w^2/8 sup(-f'')
        E=(J(-L)+l*J(xs)).exp(); f=E+(s*r)*((E-eL)*l.inv())-J(B)*(J(s*xs)-m).sq()
        c=2*J(B)+(J(1.)+(s*r)*l.inv()).abs()*l.sq()*J(up(np.exp(-L+l.hi*U)*(1+1e-14))); top=np.maximum(top,up(f.hi.max(1)+up(c.hi[:,0]*w*w/8)))
        # outside: s*x>=u1, f=1+rho(x-s)-B(x-m)^2
        vert=J(1.)+r*(m-J(float(s)))+r.sq()*(4*J(B)).inv(); X=m+r*(2*J(B)).inv(); end=J(1.)+(s*r)*(u1-1)-J(B)*(s*u1-m).sq()
        inside=(X.hi<u1.lo) if s==1 else (X.lo>-u1.lo); top=np.maximum(top,np.where(inside,end.hi,vert.hi)[:,0])
    return V,L,float(up(top.max())),B
Vs=list(np.round(np.geomspace(.0045,9,36),7))
if __name__=="__main__":
    from mpmath import iv,mpf
    with Pool(8) as p: S=p.map(search,Vs,chunksize=1); C=p.map(certify,S,chunksize=1)
    for V,L,A,B in C: print("V=%.4g L=%.4g A=%.7f B=%.4g  N(V)<=%.5f"%(V,L,A,B,A+B*V))
    Li=[(1.,0.)]+[(A,B) for _,_,A,B in C]; V1=.005; assert V1<4*float((iv.exp(-5)).a)
    pts=sorted({V1,60.}|{(a2-a1)/(b1-b2) for i,(a1,b1) in enumerate(Li) for a2,b2 in Li[:i] if b1!=b2 and V1<(a2-a1)/(b1-b2)<60})
    val=lambda v:min(((iv.mpf(A)+iv.mpf(B)*iv.mpf(v)) for A,B in Li),key=lambda z:float(z.b))
    # table part V>=V1: a line minus the concave c*V*ln(e+b/V) is largest at the ends of an interval; N<=1 beyond 60. c, b: V/k=cV with h=1.
    # small part V<V1: N/V<=(l+1+1/(l-2)+1.3 l V)/4, l=ln(4/V)>=5 (lemma of the text), on cells of l up to 60; beyond: ln(e+b/V)>=l-ln(4/b)
    for name,cst in (("general",iv.mpf(.5)),("centred",iv.mpf(2))):
        q=[(float((val(v)/(cst*iv.mpf(v)*iv.log(iv.exp(1)+1/(cst*iv.mpf(v))))).b),v) for v in pts]; s0=0
        for i in range(5350):
            l=iv.mpf([6.5+i/100,6.5+(i+1)/100]); v=4*iv.exp(-l); s0=max(s0,float(((l+1+1/(l-2)+1.3*l*v)/(4*cst*iv.log(iv.exp(1)+1/(cst*v)))).b))
        print(name,"sup N/((V/k)ln(e+k/V)): table part <= %.5f at V/h^2=%.4f; small V <= %.5f; limit %.4f"%(*max(q),s0,float((1/(4*cst)).b)))
        print("   with a variance only, square root of the larger: %.4f"%max(max(q)[0],s0)**.5)
    for share in (.4,.45,.5,.55,.6,.65,.7):
        t=1-share; V=max((share-A)/B for _,_,A,B in C if share>A); V=np.floor((V-1e-6)*1e4)/1e4; assert min(float((iv.mpf(A)+iv.mpf(B)*iv.mpf(V)).b) for _,_,A,B in C)<share
        g=t*t*V/2; print("share %.2f needs V/h^2 >= %.4f; frontier %.4f, centred %.4f; cube root %.4f, %.4f; approximate %.4f, %.4f"%(share,V,g,4*g,*(np.array([1,4])*g*(np.pi/4)**(2/3)*4/9),*(np.array([1,4])*g*(np.pi/4)**(2/3)/1.625**2)))
    print("hidden order, V/h^2=s^2/3: s, surplus, bound:",[(s,round(1-1/s,4),round(float(val(s*s/3).b),4)) for s in (1.2,1.57,1.7,2,2.5,3,4)])
