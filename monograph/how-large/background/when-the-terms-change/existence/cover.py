"""Separate check of the boxes of certify_H.py. Only the functions psi (nodes A, values P, midpoint values Q) are taken from the
certificate, as data. Own parts: P as a polynomial in the local variable u=a-c (c the middle of a segment), assembled by Lagrange
interpolation; bound on a segment by |p(u)| centred form p0+sum|p_i| r^i with bisection where needed (no Bernstein); k from
mpmath.besselk at 60 digits minus 1e-30, rounded down; own cover in s, starting from max(4,2 x0); own tail test. All else Fractions."""
import sys,os
sys.path.insert(0,'.')
from fractions import Fraction as F
import mpmath as mp, certify_H as c
mp.mp.dps=60
def k(x):
    e=mp.mpf(x.denominator)/x.numerator;a,b=mp.besselk(0,e),mp.besselk(1,e);return F(int(mp.floor((a/(a+b)-mp.mpf(10)**-30)*2**60)),2**60)
def add(*ps):
    n=max(map(len,ps));return [sum((p[i] for p in ps if i<len(p)),F(0)) for i in range(n)]
def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def sc(t,p): return [t*a for a in p]
def quad(l,r,pl,pm,pr):  # quadratic in u=a-(l+r)/2
    d=(r-l)/2; return [pm,(pr-pl)/(2*d),(pr+pl-2*pm)/(2*d*d)]
def parts(A,P,Q):
    n=len(A)-1; assert A[0]==-1 and A[-1]==1 and all(A[i]<A[i+1] for i in range(n)) and all(A[i]==-A[n-i] for i in range(n+1))
    q=[quad(A[i],A[i+1],P[i],Q[i],P[i+1]) for i in range(n)]
    Int=lambda p:[F(0)]+[p[i]/(i+1) for i in range(len(p))]
    ev=lambda p,u:sum(a*u**i for i,a in enumerate(p))
    # antiderivative Psi with Psi(0)=0, on each segment
    prim=[None]*n; mid=[i for i in range(n+1) if A[i]==0][0]; val=F(0)
    for i in range(mid,n):
        d=(A[i+1]-A[i])/2;I=Int(q[i]);I[0]=val-ev(I,-d);prim[i]=I;val=ev(I,d)
    val=F(0)
    for i in range(mid-1,-1,-1):
        d=(A[i+1]-A[i])/2;I=Int(q[i]);I[0]=val-ev(I,d);prim[i]=I;val=ev(I,-d)
    out=[]
    for i in range(n):
        m=(A[i]+A[i+1])/2;d=(A[i+1]-A[i])/2;a=[m,F(1)];D=add([F(1)],sc(-1,mul(a,a)));oma=[1-m,F(-1)]
        dpsi=[q[i][1],2*q[i][2]]
        y=add(oma,sc(-1,mul(D,q[i])));sq=sc(F(1,2),mul(y,y))
        refl=[b*(-1)**j for j,b in enumerate(prim[n-1-i])]      # Psi(-a), -a=-m-u, centre of the mirror segment is -m
        B=add(sc(2,mul(a,q[i])),prim[i],sc(-1,refl))
        C=sc(-1,add(mul(mul(D,oma),q[i]),sc(F(1,2),mul(mul(D,D),dpsi))))
        out.append((d,sq,B,C))
    return out
def below(p,r,k,depth=0):   # True if p<k on |u|<=r ; returns bound too
    b=p[0]+sum(abs(a)*r**i for i,a in enumerate(p) if i)
    if b<k:return b
    if depth>9 or p[0]>=k:return None
    best=None
    for s in (-1,1):
        h=s*r/2;n=len(p);sh=list(p)
        for i in range(n):
            for j in range(n-2,i-1,-1): sh[j]+=h*sh[j+1]
        z=below(sh,r/2,k,depth+1)
        if z is None:return None
        best=z if best is None else max(best,z)
    return best
def box(pt,x0,x1,s0,s1,k):
    m=F(-99)
    for th in (1/s0,1/s1):
        for x in (x0,x1):
            for d,sq,B,C in pt:
                z=below(add(sq,sc(th,B),sc(th*x,C)),d,k)
                if z is None:return None
                m=max(m,z)
    return m
def tail(s,k): return 2+mp.log(4*mp.mpf(s.numerator)/s.denominator)+mp.mpf(10)**-20 < mp.mpf(k.numerator)/k.denominator*s.numerator/s.denominator
if __name__=='__main__':
    part,n=map(int,sys.argv[1:]);rec=[]
    old=c.nodes
    def nodes(l,ps,s,**kw):
        r=old(l,ps,s,**kw);rec.append((F(s),r));return r
    c.nodes=nodes
    xs=[F(0),F(1,4)]
    while xs[-1]<100:xs.append(min(F(100),F(int(round(float(xs[-1])*(1.15 if xs[-1]<4 else 1.06)*64)),64)))
    for i in range(part,len(xs)-1,n):
        rec.clear();c.run(xs[i],xs[i+1]);x0,x1=xs[i],xs[i+1];K=k(x1);s=max(F(4),2*x0);w=F(0);nb=0
        assert c.klow(x1)<=K+F(1,2**60)
        for s1,(A,P,Q) in rec:
            if s1<=s:continue
            b=box(parts(A,P,Q),x0,x1,s,s1,K)
            if b is not None:s=s1;nb+=1;w=max(w,b/K)
        print(i,x0,x1,'covered' if tail(s,K) else 'NOT COVERED','boxes',nb,'tried',len(rec),'s_end %.3f'%float(s),'bound/k %.4f'%float(w),flush=True)
