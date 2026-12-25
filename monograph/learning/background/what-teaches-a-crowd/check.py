"""Checks for 'What teaches a crowd'. Usage: check.py   (numpy only, about a minute)
Every check works from the definitions; the theorems are used only as the thing compared with."""
import numpy as np
rng=np.random.default_rng(11)
def one_path():
    """Theorem 1: a path made by level, falls, or time in a mixed crowd; can the other two make it?"""
    bad=0;n=0
    def ordered(x,y):  # is y a nondecreasing function of x?
        o=np.argsort(x); x=x[o]; y=y[o]
        return all(y[i+1]>=y[i]-1e-12 for i in range(len(x)-1))
    for _ in range(3000):
        kind=rng.integers(3); T=8; b=[10.]; s=20.; d=[s]; r=[]
        g=np.sort(rng.uniform(0.02,.6,200))
        if kind==2: w=rng.uniform(0.02,.7,5); sh=rng.dirichlet(np.ones(5))*10
        for t in range(T):
            if kind==0: x=g[int(min(199,b[-1]/10*199))]
            elif kind==1: x=g[int(min(199,d[-1]/20*199))]
            else: x=1-(sh*(1-w)).sum()/sh.sum(); sh=sh*(1-w)
            r.append(x); b.append(b[-1]*(1-x)); d.append(b[-2]-b[-1])
        r=np.array(r); lev=np.array(b[:T]); fall=np.array(d[:T]); n+=1
        if not(ordered(lev,r) and ordered(fall,r)): bad+=1
    print('1. one path: %d random paths; not fitted by both level alone and falls alone: %d'%(n,bad))
def stay(path,w,f,g,l):
    """share staying; persons with weights w; f(i,d), g(i,age), l(i,p) are chances to leave, independent causes"""
    S=np.ones(len(w))
    for t in range(1,len(path)):
        S=S*(1-f(max(0,path[t-1]-path[t])))*(1-g(t))*(1-l(path[t]))
    return float((w*S).sum())
def signs():
    """Theorem 3: signs over random mixed crowds, any monotone form"""
    H,M,L=30,15,0+5; T=5
    E=[H,L,L,L,L,L]; G=[H,25,20,15,10,L]; La=[H,H,H,H,H,L]; A=[H,M,L,L]; Z=[H,L,M,L]
    P=6; c=dict(time=0,gap=0,fallEL=0,fallAZ=0,gapAZ=0,all=0); n=2000; sharp=0
    zero=lambda x:np.zeros(P)
    for _ in range(n):
        w=rng.dirichlet(np.ones(P))
        tf=np.sort(rng.uniform(0,.7,(P,31)),1); tf[:,0]=0; tl=np.sort(rng.uniform(0,.7,(P,31)),1); tt=rng.uniform(0,.5,(P,10))
        f=lambda d:tf[:,int(d)]; l=lambda p:tl[:,int(p)]; g=lambda a:tt[:,a]
        q=lambda path,ff,gg,ll:stay(path,w,ff,gg,ll); e=1e-12
        c['time']+=not(abs(q(E,zero,g,zero)-q(G,zero,g,zero))<e and abs(q(E,zero,g,zero)-q(La,zero,g,zero))<e)
        c['gap']+=not(q(E,zero,g,l)>=q(G,zero,g,l)-e and q(G,zero,g,l)>=q(La,zero,g,l)-e)
        c['fallEL']+=abs(q(E,f,g,zero)-q(La,f,g,zero))>e
        c['fallAZ']+=q(Z,f,g,l)>q(A,f,g,l)+e
        c['gapAZ']+=abs(q(Z,zero,g,l)-q(A,zero,g,l))>e and True
        c['all']+=q(E,f,g,l)<q(La,f,g,l)-e
        sharp+=q(E,f,g,zero)<q(G,f,g,zero)
    # in gapAZ time is by age and level by date: the products commute, so equality must hold
    print('3. signs, %d random mixed crowds: failures'%n,c,'| falls alone: early teaches more than gradual in %.0f per cent (form decides)'%(100*sharp/n))
def renewal():
    """Theorem 4: push' = (1-n)(1-r)push + n b. Correctors in at date 1 with price y<b fall by c a date and must meet the push."""
    bad=0;N=0;low=0
    for _ in range(4000):
        b=10.;c=rng.uniform(.3,3);nn=rng.uniform(0,.3);wT=rng.uniform(0,.3);wL=rng.uniform(0,.3);qc=rng.uniform(0,.3);pw=rng.uniform(.3,3)
        def rate(d,p): return min(1,(qc*(max(d,0)/c)**2 if d<=c+1e-9 else 9)+wT+wL*(max(p,0)/b)**pw)
        R=rate(c,b); 
        if abs((1-nn)*b*R-c)<.02: continue
        N+=1
        # (i) nobody in from date 1
        B=b;d=c;ok=True;mn=b
        for t in range(400):
            nB=(1-nn)*(1-rate(d,B))*B+nn*b if d<=c+1e-9 else 0
            if B-nB>c+1e-9 or nB-B>c+1e-9: ok=False;break
            d=B-nB;B=nB;mn=min(mn,B)
        # (ii) somebody in at date 1: does any start meet the push?
        meet=False
        for y in b-(b*np.concatenate([np.linspace(.001,.999,150),2.**-np.arange(10,30)])):
            B=b;p=y
            while p>=0:
                B=(1-nn)*(1-rate(c,p))*B+nn*b;p-=c
                if p>=0 and B-p<=0: meet=True;break
            if meet: break
        pred=(1-nn)*b*R<c
        if ok!=pred or meet==pred: bad+=1
        if ok and nn>0 and mn<nn*b/(1-(1-nn)*(1-R))-1e-9: low+=1
    print('4. newcomers: %d cases, against the border %d, below the floor %d'%(N,bad,low))
def recurring(b=10.,s=20.,k=15.,c=2.,n=.02,w=.01,mu=.02,T=2_000_000,show=True):
    A=(1-n)*(1-w);nu=1-mu;C=c/nu;bs=n*b/(1-A);m=mu*nu
    B0=n*b*(1-A*m)/(1-A+A*A*m)
    assert C<k and C<s and s-n*b>=k and mu<=.5 and w*b<k
    r=np.random.default_rng(5);J=r.random(T)<mu
    B=bs;pp=None;tot=0;tq=0;sb=0
    for j in J:
        p=B+s*j;tot+=p;tq+=p*p;sb+=B
        taught=pp is not None and pp-p>=k
        B=(1-n)*(0 if taught else 1-w)*B+n*b;pp=p
    withc=bs+mu*C;wq=(1-mu)*bs**2+mu*(bs+C)**2
    if show: print('  n=%.3f w=%.3f mu=%.3f s=%g: lasting push %.3f with, %.3f without (sim %.3f) | mean error %.3f with, %.3f without (sim %.3f) | root mean square %.2f with, %.2f without'%(n,w,mu,s,bs,B0,sb/T,withc,B0+mu*s,tot/T,wq**.5,(tq/T)**.5))
    return bs-B0-mu*(s-C)
def rec():
    print('5. pushes that come again and again (b=10 k=15 c=2)')
    for a in ((.02,.01,.02,20),(.02,0,.02,20),(.02,.05,.02,20),(.02,.2,.02,20),(.1,.1,.02,20),(.005,.01,.005,20),(.02,.01,.002,20),(.02,.01,.02,60)): recurring(n=a[0],w=a[1],mu=a[2],s=a[3],T=400_000)
one_path();signs();renewal();rec()
print('6. dates are months; n=0.004 a month (the rate in the discussion paper of 2012 of Nakov and Nuno, not measured from investors); b=10 k=15 c=0.1 s=20')
for w,mu in ((0,1/60),(.004,1/60),(.0115,1/60),(.03,1/60),(.004,1/240),(.0115,1/240)): recurring(n=.004,w=w,mu=mu,c=.1,T=1_500_000)
print('7. persons needed in each group for a two-sided test at 5 per cent with power 80 per cent (independent persons, shares leaving p1, p2):')
for a,z in ((.2,.4),(.2,.3),(.1,.2),(.05,.1)): print('  %.2f against %.2f: %d'%(a,z,np.ceil((1.96+.8416)**2*(a*(1-a)+z*(1-z))/(a-z)**2)))
