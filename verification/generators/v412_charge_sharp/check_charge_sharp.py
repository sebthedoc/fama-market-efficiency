"""Certified values for Section N27. Every bound is evaluated in exact rational arithmetic; only the printing rounds, outwards.
Units: news variance, noise variance, charge = 1.  v = error.  L, R rational parameters of the dual score."""
from fractions import Fraction as F
import math,random
K=F(9,8)
def sq(x,up,n=10**12):
    """rational bound of sqrt(x)"""
    i=math.isqrt(x.numerator*n*n//x.denominator); return F(i+1,n) if up else F(i,n)
def excess(L,R):
    """s(L,R): exact maximum over d of the two pieces of the lemma; None if not finite"""
    A=R*(1-K/L)-F(3,2)
    if A<=0: return None
    inner=(R/(8*L))**2/(4*A)                         # max b d - A d^2, b=R/(8L)
    # second piece, d >= d0 = 3L/(K R):  b d - A d^2 + (K R d/L-3)^2/6
    g=K*R/L; a2=A-g*g/6; b2=R/(8*L)-g; d0=3/g
    if a2<=0: return None
    f=lambda d:b2*d-a2*d*d+F(3,2)
    d=max(d0,b2/(2*a2)); return max(inner,f(d))/L
def best(g,L0):
    """coarse float search for good rational (L,R); the value returned is exact for the pair found"""
    b=None
    for i in range(-40,81):
        L=F(round(L0*(1+i/100)*1000),1000)
        if L<=K: continue
        for j in range(0,60):
            R=F(round(float(F(3,2)/(1-K/L))*(1.02+j*.05)*1000),1000); s=excess(L,R)
            if s is not None:
                x=g(L,s)
                if b is None or x<b[0]: b=(x,L,R)
    return b
up=lambda v:best(lambda L,s:1-F(3,2)/L+s+F(3,2)*v/L**3,max(1.7,math.sqrt(3*float(v))))
fu=lambda x,n=5:math.ceil(x*10**n)/10**n
fd=lambda x,n=5:math.floor(x*10**n)/10**n
def low(v): return 1-1/sq(3*v,False) if v>=F(3,4) else F(4,9)*v
# --- check of the algebra of the lemma: random points, exact arithmetic
def p(t): return (3*t-t**3)/2 if abs(t)<=1 else F(1 if t>0 else -1)
def dp(t): return F(3,2)*(1-t*t) if abs(t)<=1 else F(0)
random.seed(1);bad=0;near=F(10)
for _ in range(60000):
    L=F(random.randint(1200,8000),1000);R=F(3,2)/(1-K/L)*F(random.randint(110,400),100);s=excess(L,R)
    if s is None: continue
    t=F(random.randint(-3000,3000),1000);d=F(random.randint(-2000,2000),1000)*F(1,random.choice([1,10,100]))
    z=L*t;D=L*d;e=z-D;r=R/L**3;chi=r*D-(3*d+R*d*K/L)/L**2
    lhs=1-dp(t)/L-r*D*(z-p(t))-F(3,2)*e*e/L**3+chi*e
    m=1-F(3,2)/L+s-lhs; bad+=m<0; near=min(near,m*L**3)
print('lemma: violations',bad,' least margin*L^3',float(near))
if __name__=='__main__':
    print('a=0:  v | rule >= | hidden <= | all <= | ratio hidden, all | L,R hidden')
    for v in (F(1,10),F(1,4),F(1,2),F(3,4),F(1),F(3,2),F(2),F(3),F(5),F(10),F(30),F(100),F(1000)):
        h=up(v);g=up(4*v);l=low(v)
        print('%8.2f  %.5f  %.5f  %.5f   %.4f %.4f  %s %s'%(v,fd(l),fu(h[0]),fu(g[0]),fu(h[0]/l,4),fu(g[0]/l,4),h[1],h[2]),flush=True)
    print('a>0: charge/sqrt(V0) | rule >= | hidden <= | all <= | ratios | errors allowed for all orders, in (V0^2/3)^(1/3)')
    s3=sq(F(3),False)
    def rule(V0):
        b=F(-9);L0=(3*float(V0))**(1/3)
        for i in range(-30,40):
            L=F(round(L0*(1+i/100)*1000),1000);al=L*L/(2*V0)
            if L>1 and al<=1: b=max(b,(1-al/3)*(1-1/L)-al*al/12-al/(L*s3))
        return b
    def peak(V0):
        a=1/(2*V0);L0=(3*float(V0))**(1/3)+.5
        # surplus <= 1-3/(2L)+s+V(3/(2L^3)-a(1-3/(2L))): need the bracket <= 0
        def g(L,s):
            br=F(3,2)/L**3-a*(1-F(3,2)/L); return 1-F(3,2)/L+s+max(F(0),br)*V0
        return best(g,L0)
    for c in (F(3,1000),F(1,100),F(3,100),F(1,10),F(1,5),F(3,10),F(2,5)):
        V0=1/c**2;l=rule(V0);h=peak(V0);g=peak(4*V0)
        # error range: V (in units with charge 1) is excluded if some (L,R) gives a bound below l; charge halved -> V->4V, V0->4V0
        a=1/(8*V0);lo=F(0);hi=None;L0=(12*float(V0))**(1/3)
        for i in range(-85,400,3):
            L=F(round(L0*(1+i/100)*1000),1000)
            if L<=F(6,5): continue
            for m in (F(21,20),F(3,2),2,3):
                s=excess(L,m*F(3,2)/(1-K/L))
                if s is None: continue
                br=F(3,2)/L**3-a*(1-F(3,2)/L);sl=l-(1-F(3,2)/L+s)
                if br>0 and sl>0: lo=max(lo,sl/br)
                if br<0 and sl<0: hi=sl/br if hi is None else min(hi,sl/br)
        vs=(4*(float(V0)**2/3)**(1/3))
        print('%.3f  %.5f  %.5f  %.5f   %.4f %.4f   [%.3f, %s]'%(c,fd(l),fu(h[0]),fu(g[0]),fu(h[0]/l,4),fu(g[0]/l,4),float(lo)/vs,'%.3f'%(float(hi)/vs) if hi else '-'),flush=True)
