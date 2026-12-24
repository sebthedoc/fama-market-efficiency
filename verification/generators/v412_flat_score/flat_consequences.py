"""Consequences of the certified pairs in appendix CH of the core text, interval arithmetic (mpmath iv, 53 bits). h=1, w=V/h^2; V/k=w/2 in general, 2w if centred.
Pairs are read from flat_certify.out (psi_L, psi''<=1) and best_score_certify.out; printed numbers are rounded outwards."""
import re
from mpmath import iv, mpf
def pairs(f): return [(iv.mpf(A)+iv.mpf('1e-7'),iv.mpf(B)*iv.mpf('1.001')) for A,B in (re.search(r'A=(\S+) B=(\S+)',x).groups() for x in open(f) if x.startswith('V='))]
one=[(iv.mpf(1),iv.mpf(0))]; P1=one+pairs('flat_certify.out'); P=P1+pairs('best_score_certify.out')
print("pairs:",len(P1)-1,len(P)-len(P1)); assert len(P1)==37 and len(P)==59
# (S1): lower bound of w/N(w)^2. On a line w/(A+Bw)^2 increases up to w=A/B and then decreases, so on any interval it is least at an end.
# So on a partition of [.005,60] choose ANY one line on each cell: bound = min over cells of the two end values. No crossing points are needed.
def S1(L,n=6000):
    r=(60/.005)**(1/n); pt=[.005*r**i for i in range(n)]+[60.]; m=None
    for a,b in zip(pt,pt[1:]):
        g=(a+b)/2; A,B=min(L,key=lambda z:float((z[0]+z[1]*g).b)); v=min((iv.mpf(x)/(A+B*x)**2).a for x in (a,b))
        if m is None or v<m[0]: m=(v,a)
    return m
m,at=S1(P); print("inf w/N(w)^2 on [.005,60] >= %.5f near w=%.4f; so c >= %.4f general, %.4f centred"%(float(m),at,float(m)/2,2*float(m)))
assert m/2>mpf('2.56') and 2*m>mpf('10.2')
# w>=60: N<=1, w/N^2>=60. w<=.005: N<=(w/4)(l+2), l=ln(4/w), since 1+1/(l-2)+1.3lw<=2; w(l+2)^2 increases in w for l>0. So w/N^2>=16/(w(l+2)^2) at w=.005.
w=iv.mpf('.005'); l=iv.log(4/w); assert (1/(l-2)+iv.mpf('1.3')*l*w).b<1; print("w<=.005: w/N^2 >= %.2f"%float((16/(w*(l+2)**2)).a)); assert (16/(w*(l+2)**2)).a>m
# variance only: surplus share <= sqrt(N_1(w)). Share >= s forces N_1>=s^2, so w>=max (s^2-A)/B over the pairs.
for s in ('.4','.5','.6','.7'):
    q=iv.mpf(s)**2; w=max(((q-A)/B).a for A,B in P1[1:] if (q-A).a>0); t=1-iv.mpf(s); print("variance only, share %s: w >= %.5f, frontier %.5f general, %.5f centred"%(s,float(w),float((t*t*w/2).a),float((2*t*t*w).a)))
print("hidden order, V/(k share^2)=2s^2/(3(1-1/s)^2), least at s=2: 32/3")
