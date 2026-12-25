"""Third check of boxes.jsonl: P assembled here from the definition (not cover.py, not certify_H.py),
Fractions, shifted-coefficient/Bernstein bound on halves; k(x1) from sums in floating point with a margin for rounding.
k: K0=int exp(-e cosh t) (decreasing), K1=e int exp(-e cosh t) sinh(t)^2; Riemann sums bracket them."""
import json,math
from fractions import Fraction as F
from math import comb
import numpy as np
R=[json.loads(l) for l in open('boxes.jsonl')]
def kl(x):
    e=1/float(x);L=math.acosh(1+745/e) if e>0 else 0;L=min(L,60);n=400000;h=L/n;t=np.linspace(0,L,n+1)
    f=np.exp(-e*np.cosh(t));K0=h*(f.sum()-f[0])            # right sums of a decreasing function: below K0
    g=f*np.cosh(t);K1=h*(g.sum()+2*g.max())+1e-9           # unimodal: |sum-int|<=h*max; the rest above L is < 1e-300
    return K0/(K0+K1)*(1-1e-9)
def pol(*c):return [F(a) for a in c]
def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return r
def add(*P):return [sum((p[i] for p in P if i<len(p)),F(0)) for i in range(max(map(len,P)))]
def ev(p,x):
    s=F(0)
    for a in p[::-1]:s=s*x+a
    return s
def quad(a,b,A,M,B):# through (a,A),((a+b)/2,M),(b,B), in powers of alpha itself
    m=(a+b)/2;L=lambda u,v,w,y:[y*v*w/((u-v)*(u-w)),-y*(v+w)/((u-v)*(u-w)),y/((u-v)*(u-w))]
    return add(L(a,m,b,A),L(m,a,b,M),L(b,a,m,B))
def bern(p,a,b,n=8):
    h=b-a;q=list(p)+[F(0)]*(n+1-len(p))
    for i in range(n+1):
        for j in range(n-1,i-1,-1):q[j]+=a*q[j+1]
    q=[c*h**i for i,c in enumerate(q)];return max(sum(F(comb(i,j),comb(n,j))*q[j] for j in range(i+1)) for i in range(n+1))
assert F(R[0]['x'][0])==0 and F(R[-1]['x'][1])==100 and all(a['x'][1]==b['x'][0] for a,b in zip(R,R[1:]))
D=pol(1,0,-1);nb=0;worst=0;slack=9;seg=0;cnt=[];rnd=np.random.default_rng(1);dev=0;deg=0
for r in R:
    x0,x1=map(F,r['x']);k=kl(x1);S=list(map(F,r['s']));assert S[0]<=max(F(4),2*x0) and all(a<b for a,b in zip(S,S[1:])) and len(S)==len(r['psi'])+1
    t=float(S[-1]);slack=min(slack,k*t/(2+math.log(4*t)));cnt.append(len(r['psi']))
    for a0,b0,f in zip(S,S[1:],r['psi']):
        A=[F(v,2**24) for v in f['A']];P=[F(v,2**15) for v in f['P']];Q=[F(v,2**15) for v in f['Q']];n=len(A)-1
        assert len(P)==n+1 and len(Q)==n and A[0]==-1 and A[-1]==1 and all(A[i]<A[i+1] for i in range(n)) and all(A[i]==-A[n-i] for i in range(n+1))
        q=[quad(A[i],A[i+1],P[i],Q[i],P[i+1]) for i in range(n)]
        I=[];c=F(0)
        for i in range(n):
            p=[F(0)]+[v/(j+1) for j,v in enumerate(q[i])];p[0]=c-ev(p,A[i]);I.append(p);c=ev(p,A[i+1])
        m=0
        for i in range(n):
            Dp=mul(D,q[i]);y=add(pol(1,-1),[-v for v in Dp]);sq=[v/2 for v in mul(y,y)]
            B=add(mul(pol(0,2),q[i]),I[i],[-v*(-1)**j for j,v in enumerate(I[n-1-i])])
            d=[j*v for j,v in enumerate(q[i])][1:];C=add([-v for v in mul(Dp,pol(1,-1))],[-v/2 for v in mul(mul(D,D),d)])
            for th in (1/a0,1/b0):
                for x in (x0,x1):
                    pp=add(sq,[th*v for v in B],[th*x*v for v in C]);deg=max(deg,len(pp)-1);m=max(m,bern(pp,A[i],A[i+1]))
            seg+=1
        # the definition itself, in floating point, inside the box, at random places
        gx=np.linspace(-1,1,200001);af=[float(v) for v in A];ii=np.clip(np.searchsorted(af,gx,'right')-1,0,n-1)
        co=np.array([[float(v) for v in z] for z in q]);ps=co[ii,0]+gx*(co[ii,1]+gx*co[ii,2]);dp=co[ii,1]+2*gx*co[ii,2]
        cu=np.concatenate([[0],np.cumsum((ps[1:]+ps[:-1])/2*np.diff(gx))]);M=cu-cu[::-1];d=1-gx*gx
        for _ in range(4):
            x=rnd.uniform(float(x0),float(x1));th=rnd.uniform(1/float(b0),1/float(a0))
            v=(.5*(1-gx-d*ps)**2+th*(2*gx*ps+M-x*(d*(1-gx)*ps+.5*d*d*dp))).max();dev=max(dev,v/float(m))
        assert float(m)<k*(1-1e-6);nb+=1;worst=max(worst,float(m)/k)
print('intervals',len(R),'with boxes',sum(c>0 for c in cnt),'boxes',nb,'per interval',min(c for c in cnt if c),'to',max(cnt),'segments',seg,'degree',deg)
print('largest bound/k %.4f; least k*s/(2+ln 4s) at the end of a cover %.4f; largest value inside a box by the definition / bound %.4f'%(worst,slack,dev))
print('first interval without a box starts at',R[cnt.index(0)]['x'])
