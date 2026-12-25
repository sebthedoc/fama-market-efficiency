"""Robustness checks for REPORT.md, Section 'Robustness'. numpy/scipy. Usage: robust.py risk|gradual|spread|life [seed]
Value v_t moves with public news eta_t; error e_t = b_t + s_t - x_t; price v_t + e_t.
Fall seen by the crowd from t-1 to t: e_{t-1}-e_t-eta_t. b=10 s=20 k=15 unless said."""
import sys, math, itertools
import numpy as np
from scipy.optimize import minimize_scalar, brentq
Q=lambda z:.5*math.erfc(z/math.sqrt(2))
b,s,k=10.,20.,15.
gh_x,gh_w=np.polynomial.hermite_e.hermegauss(80); gh_w=gh_w/gh_w.sum()
def ce(gain,w,g):
    """best certainty equivalent of holding y>=0 units with per-unit gain (already net of c); CARA g"""
    def f(y):
        a=-g*y*gain; m=a.max(); return (m+math.log(np.sum(w*np.exp(a-m))))/g
    r=minimize_scalar(f,bounds=(0,60/g),method='bounded',options={'xatol':1e-10}); return max(0,-r.fun),r.x
def risk():
    print('R1. news spread evenly between -h and +h. D* = foreseen fall that just pays; theorem: c < D* <= c+h, crowd never taught if D*+h<k<=s-h')
    for h,g,F,c in itertools.product((1.,3.),(.1,1.,5.),(.05,.5),(0.,1.)):
        n=2000; eta=h*(2*(np.arange(n)+.5)/n-1); w=np.full(n,1/n)
        Ds=brentq(lambda D:ce(D-c+eta,w,g)[0]-F,c+1e-9,c+h-1e-6) if ce(h-1e-6+eta,w,g)[0]>F else c+h
        print('  h=%g caution=%g entry bill=%g c=%g: D*=%.3f  D*+h=%.3f never taught:%s'%(h,g,F,c,Ds,Ds+h,Ds+h<k and k<=s-h))
    print('R2. normal news, s.d. sig. D*=c+sig*sqrt(2*g*F). least-attack equilibrium. h1=lesson at date 1, h=later per date')
    for sig,g,F,c in itertools.product((1.,3.,5.),(.1,1.),(.05,.5),(0.,1.)):
        D=c+sig*math.sqrt(2*g*F); eT=min(b,D)            # error at the date the crowd is taught (it is gone one date later)
        if D>=s: print('  sig=%g g=%g F=%g c=%g: D*=%.2f nobody comes even at first'%(sig,g,F,c,D)); continue
        def val(g0):                                     # one corrector short from a date with error g0 to next, error b if not taught
            n=400; z=(np.arange(n)+.5)/n                 # fine grid of news by quantiles
            from scipy.special import ndtri
            eta=sig*ndtri(z); fall=g0-b-eta
            return ce(np.where(fall>=k,g0-eT-eta,fall)-c,np.full(n,1/n),g)[0]
        g0=brentq(lambda x:val(x)-F,b-5*sig,b+s); g0=min(g0,b+s)
        h1=Q((k-(g0-b))/sig); h=Q(k/sig); stay=val(b)
        print('  sig=%g caution=%g entry bill=%g c=%g: D*=%5.2f first error %5.2f | lesson at date 1: empty %.4f with %.6f | later %.2e a date | pay of a newcomer later %.4f < %g: %s'%(sig,g,F,c,D,g0,Q((k-s)/sig),h1,h,stay,F,stay<F))
def gradual():
    """Correctors are in through dates 0..n-1 and out from date n on: each fall up to n is c, p_n=b_n.
    Tried for n=1..59; kept if the amount sold is never negative and every later fall is <= c.
    That no other path without chance exists: Theorem 4.3 for b*K<1, and the text below it for the last two rows."""
    print('G. b_{t+1}=b_t(1-q(fall)). q(d)=min(1,a d^2), c=2, s=20, b=10. bound: b - b*K*c/(1-b*K), K=sup q/d on (0,c]')
    c=2.
    def run(x,d,q,T=5000):
        big=0
        for _ in range(T): y=x*(1-q(d)); d=x-y; x=y; big=max(big,d)
        return x,big
    for a in (.0025,.005,.01,.02,.04,.049,.06,.1):
        q=lambda d:min(1,a*max(d,0)**2); K=a*c; found=[]
        for n in range(1,60):
            B=[None,b]
            for t in range(1,n): B.append(B[t]*(1-q(c)))
            p=[B[n]+c*(n-t) for t in range(n+1)]; end,big=run(B[n],c,q)
            if p[0]<b+s and all(p[t]<B[t]-1e-12 for t in range(1,n)) and big<=c+1e-12: found.append((n,p,end))
        E,_=run(b,s,q); bd='%.4f'%(b-b*K*c/(1-b*K)) if b*K<1 else 'none'
        print('  a=%.4f b*K=%.2f bound %s, empty market %.4f, with correctors: %s'%(a,b*K,bd,E,'; '.join('out from date %d, prices %s, final error %.4f'%(n,[round(v,2) for v in p],e) for n,p,e in found)))
def enum(b,s,nextpush,c,T,cap):
    """all nonrandom equilibria on the integer grid; nextpush(b_t,maxfall_t,fall_t)->b_{t+1}"""
    out=[]
    def ok(x,f): return -c<=f<=c if x==0 else f==(c if x>0 else -c)
    def go(t,bt,M,ps,xs):
        if t==T+1:
            if xs[-1]==0: out.append((tuple(ps),tuple(xs)))
            return
        base=bt+(s if t==0 else 0)
        cand=range(base-cap,base+cap+1) if t==0 else ([ps[-1]-c] if xs[-1]>0 else [ps[-1]+c] if xs[-1]<0 else range(ps[-1]-c,ps[-1]+c+1))
        for p in cand:
            x=base-p
            if abs(x)>cap: continue
            if t==0: go(1,bt,0,[p],[x]); continue
            f=ps[-1]-p; M2=max(M,f); go(t+1,nextpush(bt,M2,f),M2,ps+[p],xs+[x])
    go(0,b,0,[],[]); return out
def spread():
    print('T. people with different thresholds k_i; each leaves for good after the first fall >= k_i. All nonrandom equilibria on a grid')
    ths={'k=1:3,4:3,15:4 persons':{1:3,4:3,15:4},'k=2:6,12:4':{2:6,12:4},'k=1:9,20:1':{1:9,20:1},'k=3..12 one each':{i:1 for i in range(3,13)}}
    for lbl,th in ths.items():
        B=sum(th.values())
        for c in (1,2,5):
            push=lambda bt,M,f:sum(n for kk,n in th.items() if kk>M)
            E=enum(B,20,push,c,9,45); Fc=sum(n for kk,n in th.items() if kk<=c)
            p=[B+20,B]; M=20
            for _ in range(20): M=max(M,p[-2]-p[-1]); p.append(push(0,M,0))
            print('  %s c=%d: equilibria %d, price %s, predicted final %d, empty market final %d'%(lbl,c,len(E),E[0][0] if E else None,B-Fc,p[-1]))
    print('G2. gradual crowd on the grid (push loses floor(fall^2/4)), c=2')
    E=enum(10,20,lambda bt,M,f:max(0,bt-(max(f,0)**2)//4),2,9,45); print('  equilibria',len(E),E[0])
def life(seed):
    """simulate the normal-news market with correctors: first lesson date; against the formula 1/h"""
    r=np.random.default_rng(seed); sig,g,F,c=5.,1.,.05,1.
    h=Q(k/sig); n=20000; left=n; t=1; tot=0; T=0
    # price-by-price simulation after date 1 (error constant b)
    alive=np.ones(n,bool); when=np.zeros(n)
    while alive.any() and t<20000:
        eta=r.normal(0,sig,alive.sum()); hit=-eta>=k; idx=np.flatnonzero(alive); when[idx[hit]]=t; alive[idx[hit]]=False; t+=1
    print('L. seed %d: mean dates until the news alone teaches the crowd, simulated %.1f, formula %.1f; empty market: 1/0.84 at once'%(seed,when.mean(),1/h))
a=sys.argv[1]
{'risk':risk,'gradual':gradual,'spread':spread}.get(a,lambda:life(int(sys.argv[2])))()
