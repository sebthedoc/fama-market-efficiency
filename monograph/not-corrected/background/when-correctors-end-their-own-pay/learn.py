"""A crowd that learns from falls, from time and from the level of the price.  Usage: learn.py border|map|low|clock
Model: value 0, p_t = b_t + s_t - x_t, s_0=s, s_t=0 later, b_0=b_1=b, and for t>=1
   b_{t+1} = b_t (1 - r_t),   r_t = min(1, wF q(d_t) + wT + wL l(p_t)),   d_t = p_{t-1}-p_t.
Equilibrium without chance: x_t>=0, p_{t-1}-p_t<=c, with equality whenever x_{t-1}>0 (and -c<=fall).
solve() searches from this definition alone and uses no theorem: where nobody corrects the next price is free, so every
next price on a fine grid is tried, and roots are refined where the amount sold comes back to 0.
check() then tests every path that is found, at every date, against the definition."""
import sys
def rate(m,d,p): return min(1,m['wF']*m['q'](max(d,0))+m['wT']+m['wL']*m['l'](p))
def check(m,p,tol=1e-7):
    """free entry at every date, pushes recomputed from the prices"""
    b,s,c=m['b'],m['s'],m['c']; B=b
    for t in range(len(p)):
        push=B+(s if t==0 else 0); x=push-p[t]
        if x<-tol: return 'sold<0 at %d'%t
        if t+1<len(p):
            f=p[t]-p[t+1]
            if f>c+tol: return 'entry pays at %d'%t
            if f<-c-tol: return 'buying pays at %d'%t
            if x>tol and abs(f-c)>tol: return 'holders lose at %d'%t
        if t>=1: B=B*(1-rate(m,p[t-1]-p[t],p[t]))
    return 'ok'
def solve(m,T=60,G=400,depth=3):
    """all paths found; T dates; re-entry after leaving is tried up to `depth` times, at each of the first 12 dates"""
    b,s,c=m['b'],m['s'],m['c']; out=[]
    def fall(t,B,p,d):
        """from date t (push B, price p<B, last fall d) fall by c a date; list of amounts sold until <=0 or price<0"""
        xs=[];st=[]
        while True:
            xs.append(B-p); st.append((t,B,p,d))
            if B-p<=0 or p<0: return xs,st
            B=B*(1-rate(m,d,p)); p-=c; d=c; t+=1
    def attack(pre,t,B,lo,hi,left):
        """correctors in at date t with a price in (lo,hi), push B; find prices for which they can leave at a later date"""
        if hi-lo<1e-9: return
        def ev(p):
            xs,st=fall(t,B,p,pre[-1]-p if t>0 and pre else c); return xs,st
        def at(p,j):
            xs,_=ev(p); return xs[j] if len(xs)>j else (-1 if xs[-1]<=0 else 1)
        g=sorted([lo+(hi-lo)*(i+.5)/G for i in range(G)]+[hi-(hi-lo)*2.**-i for i in range(8,30)])
        jmax=int(b/c)+2
        for j in range(1,jmax+1):
            v=[at(p,j) for p in g]
            for i in range(len(g)-1):
                if (v[i]>0)!=(v[i+1]>0):
                    a,z=g[i],g[i+1]; fa=v[i]>0
                    for _ in range(60):
                        mid=(a+z)/2
                        if (at(mid,j)>0)==fa: a=mid
                        else: z=mid
                    xs,st=ev(a if fa else z)
                    if len(xs)<=j or abs(xs[j])>1e-6 or min(xs[1:j] or [1])<=0 or st[j][2]<0: continue
                    tj,Bj,pj,dj=st[j]
                    free(pre+[q[2] for q in st[:j]]+[Bj],tj,Bj,c,left-1)
    def free(pre,t,B,d,left):
        """nobody corrects at date t: price = push B = pre[-1]"""
        p=list(pre); 
        while True:
            nB=B*(1-rate(m,d,B))
            if left>0 and t<=12: attack(p,t+1,nB,max(0,B-c),nB,left)
            if B-nB>c+1e-9: return
            p.append(nB); d=B-nB; B=nB; t+=1
            if t>=T: out.append(p); return
    # date 0: p_1 is anything from 0 to b; correctors must be in at date 0 since s>c
    free([b+c,b],1,b,c,depth)
    G1=G
    # correctors in at date 1: price p_1<b, p_0=p_1+c
    def attack1():
        g=[b*(i+.5)/(4*G1) for i in range(4*G1)]+[b*(1-2.**-i) for i in range(8,34)]; g=sorted(set(g))   # finer near b
        def ev(p): return fall(1,b,p,c)
        def at(p,j):
            xs,_=ev(p); return xs[j] if len(xs)>j else (-1 if xs[-1]<=0 else 1)
        for j in range(1,int(b/c)+3):
            v=[at(p,j) for p in g]
            for i in range(len(g)-1):
                if (v[i]>0)!=(v[i+1]>0):
                    a,z=g[i],g[i+1]; fa=v[i]>0
                    for _ in range(60):
                        mid=(a+z)/2
                        if (at(mid,j)>0)==fa: a=mid
                        else: z=mid
                    xs,st=ev(a if fa else z)
                    if len(xs)<=j or abs(xs[j])>1e-6 or min(xs[:j])<=0 or st[j][2]<0: continue
                    path=[st[0][2]+c]+[q[2] for q in st[:j]]+[st[j][1]]
                    free(path,st[j][0],st[j][1],c,depth-1)
    attack1()
    good=[]
    for p in out:
        assert check(m,p)=='ok',(check(m,p),p[:8])
        if not any(max(abs(u-v) for u,v in zip(p,g))<1e-5 for g in good): good.append(p)
    return good
def exitdate(m,p):
    B=m['b'];last=0
    for t in range(1,len(p)):
        if B-p[t]>1e-6: last=t
        B*=1-rate(m,p[t-1]-p[t],p[t])
    return last+1
def empty(m,T=60):
    p=[m['b']+m['s'],m['b']]
    while len(p)<=T: p.append(p[-1]*(1-rate(m,p[-2]-p[-1],p[-1])))
    return p
sharp=lambda d:float(d>=15); line=lambda p:p/10
def M(wF,wT,wL,q=sharp,l=line,b=10.,s=20.,c=2.): return dict(b=b,s=s,c=c,q=q,l=l,wF=wF,wT=wT,wL=wL)
def border():
    print('Border: out from date 1 iff b(wF q(c)+wT+wL l(b))<=c. Example b=10 s=20 c=2; q smooth = min(1,(d/15)^2)')
    bad=0;n=0;multi=0;none=0
    smooth=lambda d:min(1,(d/15)**2)
    for q,name in ((sharp,'sharp'),(smooth,'smooth')):
        for l,ln in ((line,'p/b'),(lambda p:(p/10)**2,'(p/b)^2'),(lambda p:max(0,p-5)/5,'(p-5)+/5')):
            for wF in (.3,.6):
                for wT in (0,.05,.1,.15,.19,.21,.3):
                    for wL in (0,.05,.1,.15,.19,.21,.3):
                        if wF+wT+wL>1: continue
                        m=M(wF,wT,wL,q,l); S=solve(m,T=30,G=60,depth=2); R=10*(wF*q(2)+wT+wL*l(10))
                        if abs(R-2)<1e-9: continue
                        n+=1; e=[exitdate(m,p) for p in S]
                        if not S: none+=1; print('  no equilibrium without chance:',name,ln,wF,wT,wL)
                        if len(S)>1: multi+=1; print('  several:',name,ln,wF,wT,wL,e)
                        if S and (e==[1])!=(R<2): bad+=1; print('  BORDER WRONG',name,ln,wF,wT,wL,R,e)
                        if wL==0 and S:
                            r=wF*q(2)+wT; k=1
                            while 10*(1-r)**(k-1)*r>2: k+=1
                            if e!=[k]: bad+=1; print('  EXIT DATE WRONG',name,wF,wT,e,k)
    print('  cases %d, against the border or the exit date %d, with several equilibria %d, with none %d'%(n,bad,multi,none))
def mapp():
    print('Map. wF=1-wT-wL, q sharp (falls of 15 or more), l(p)=p/b. Cell: date from which nobody corrects / error at date 10 / dates 2-200 summed error')
    print('  empty market: error 0 from date 2 on or tiny. Gain of correctors at date 0: b+s-p_0 (18 if out from date 1)')
    ws=(0,.01,.05,.1,.15,.2,.25,.3)
    for wT in ws:
        row=[]
        for wL in ws:
            m=M(1-wT-wL,wT,wL); S=solve(m,T=200,G=60,depth=1); 
            row.append(' ; '.join('%d/%.2f/%.0f'%(exitdate(m,p),p[10],sum(p[2:])) for p in S) or 'none')
        print('  wT=%.2f | '%wT+' | '.join('%-12s'%r for r in row))
    print('  columns wL =',ws)
def low():
    print('Low prices teach. wF=0.4 sharp, wT=0, l(p)=1 for p<=6, 0 for p>=9, straight between. Paths without chance:')
    for wL in (.1,.2,.25,.3,.35,.4,.5,.6):
        m=M(.4,0,wL,sharp,lambda p:min(1,max(0,(9-p)/3))); S=solve(m,T=60,G=200,depth=1)
        print('  wL=%.2f: %d'%(wL,len(S)),[('out from %d'%exitdate(m,p),[round(v,2) for v in p[:7]],'at 60: %.2f'%p[-1]) for p in S[:4]])
def clock():
    print('Clock: all give up together at the end of date N (push b up to N, 0 after), unless a fall of k=15 comes first')
    for N in (3,10,20):
        b,s,c=10,20,2; push=[b+s]+[b]*N+[0]*8
        # every whole-number path that meets the definition
        def go(ps):
            t=len(ps)
            if t==len(push): return [ps] if push[-1]-ps[-1]==0 else []
            x=push[t-1]-ps[-1]; o=[]
            for p in ([ps[-1]-c] if x>0 else range(ps[-1]-c,ps[-1]+c+1)):
                if 0<=p<=push[t]: o+=go(ps+[p])
            return o
        E=[e for p0 in range(0,b+s+1) for e in go([p0])]
        print('  N=%d: equilibria %d, price %s'%(N,len(E),E[0]))
dict(border=border,map=mapp,low=low,clock=clock)[sys.argv[1]]()
