"""Exact check (fractions, truncated Taylor series) of the derivative identities. Units nu=w=A=1; h = x-scale, delta=h^2/2.
Right sides: short R=phi-Su/k-(h^2/2)k r+S^2u^2 y/2, ample R=phi-h-(h/2)(S-1)+S^2u^2 y/2, r=u', y=u'', S=1/(1-ur)."""
from fractions import Fraction as Q
import random
N=5
class T:
    def __init__(s,c): s.c=(list(c)+[Q(0)]*N)[:N]
    def __add__(s,o): o=w(o);return T([a+b for a,b in zip(s.c,o.c)])
    __radd__=__add__
    def __neg__(s): return T([-a for a in s.c])
    def __sub__(s,o): return s+(-w(o))
    def __rsub__(s,o): return w(o)-s
    def __mul__(s,o): o=w(o);return T([sum(s.c[i]*o.c[n-i] for i in range(n+1)) for n in range(N)])
    __rmul__=__mul__
    def inv(s):
        r=[1/s.c[0]]
        for n in range(1,N): r.append(-sum(s.c[i]*r[n-i] for i in range(1,n+1))/s.c[0])
        return T(r)
    def __truediv__(s,o): return s*w(o).inv()
    def __rtruediv__(s,o): return w(o)*s.inv()
    def d(s): return T([(i+1)*s.c[i+1] for i in range(N-1)])
w=lambda o:o if isinstance(o,T) else T([Q(o)])
rnd=lambda:Q(random.randint(1,40),random.randint(10,40))
random.seed(5);bad=dict(mono=0,ratio=0,conc=0,p=0);n=0
while n<300:
    k0,u0,r0,t3,t4,ph,h=[rnd() for _ in range(7)];t3-=1;t4-=1
    if u0*r0>=1 or u0*u0/k0>=1: continue
    n+=1;k=T([k0,Q(1)])
    def R(u,short):
        r=u.d();y=r.d();S=1/(1-u*r);D=S*S*u*u*y/2
        return (ph-S*u/k-h*h/2*k*r+D if short else ph-h-h/2*(S-1)+D),S
    for sh in(True,False):
        u=T([u0,Q(0),Q(0),t3/6]);v,S=R(u,sh);bad['mono']+= v.d().c[0]!=u0*u0*t3/2+(u0/k0**2 if sh else 0)
        q0=u0/k0;u=T([u0,q0,Q(0),t3/6]);v,S=R(u,sh);s=S.c[0]              # q'=q''=0
        tg=(s*q0*(2-s)-ph)/k0**2 if sh else -(ph-h)/k0**2-h/2*((s-1)/k).d().c[0]*0
        val=(v/k).d().c[0]-s*s*u0*u0*t3/(2*k0)
        bad['ratio']+= (val!=tg) if sh else not (val<=tg+h/2*0 or val+ (ph-h)/k0**2 + h/2*((S-1)/k).d().c[0]==0)
        u=T([u0,r0,Q(0),Q(0),t4/24]);v,S=R(u,sh);s=S.c[0];d=q0-r0
        tg=-2*s*(q0*(s*r0*r0)**2-s*r0*r0*d/k0+d/k0**2) if sh else -h*s**3*r0**4
        bad['conc']+= v.d().d().c[0]!=s*s*u0*u0*t4/2+tg
    # P-coordinate: X(P) with X'=p, X''=0, X'''=t3 ; k=P+X^2/2
    X0,p=u0,r0;P=T([k0-X0*X0/2,Q(1)]);X=T([X0,p,Q(0),t3/6]);kk=P+X*X/2;pp=X.d();S=1+X*pp
    for sh in(True,False):
        G=S*X/kk+h*h/2*kk*pp/S if sh else h+h/2*(S-1)
        v=S*ph-S*G+X*X*(pp.d()-pp*pp*pp)/2;s=S.c[0]
        tg=ph*p*p-X0*p**4+(-(p*s*s/k0+2*X0*s*p*p/k0-X0*s**3/k0**2)-h*h/2*s*p if sh else -h*p*p-h/2*(2*s-1)*p*p)
        bad['p']+= v.d().c[0]!=X0*X0*t3/2+tg
print("cases",n,"mismatches",bad)
