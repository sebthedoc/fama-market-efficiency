"""Checks for REPORT.md. Standard library + numpy/scipy. Value 0, p_t = b_t + s_t - x_t.
A corrector holding one unit short from t to t+1 gets p_t - p_{t+1} - c (long: the reverse).
Crowd: believers push b until, at some t>=1, p_{t-1}-p_t >= k; then b=0 from t+1 on."""
import sys, math
sys.setrecursionlimit(10000)
def equilibria(b,s,k,c,X,T=10):
    """ALL nonrandom equilibria on the integer grid, dates 0..T, x_T=0, |x|<=X (X=None: 60)."""
    cap = 60 if X is None else X; out=[]
    def ok(x,fall):               # free entry; at the cap the pay may exceed the bill
        if x==0: return X==0 or -c<=fall<=c
        if x>0:  return fall==c or (X is not None and x==cap and fall>=c)
        return fall==-c or (X is not None and x==-cap and fall<=-c)
    def go(t,bt,ps,xs):           # bt = push of the believers at date t
        if t==T+1:
            if xs[-1]==0: out.append((tuple(ps),tuple(xs)))
            return
        base=bt+(s if t==0 else 0)
        for x in range(-cap,cap+1):
            p=base-x
            if t and not ok(xs[-1],ps[-1]-p): continue
            nb=0 if (bt==0 or (t>=1 and ps[-1]-p>=k)) else bt
            go(t+1,nb,ps+[p],xs+[x])
    go(0,b,[],[]); return out
def show(lbl,E):
    print(lbl,'number of equilibria:',len(E))
    for p,x in E[:4]: print('   price',p,'\n   short',x)
print('A. empty market b=10 s=20 k=15 c=2: price 30,10,0,0..; one unit short from date 0 to 2 earns 30-4 = 26')
show('A. free entry b=10 s=20 k=15 c=2;',equilibria(10,20,15,2,None))
show('A. large lasting mistake b=30 s=20 k=10 c=2;',equilibria(30,20,10,2,None,T=7))
show('A. bill above threshold c=16 k=15 (theorem does not apply), b=10 s=20;',equilibria(10,20,15,16,None,T=5))
print('\nB. limit X on the total position, b=10 s=20 k=15 c=2. Claim: heals surely iff X<=5, can heal iff X<=13')
for X in range(0,21):
    E=equilibria(10,20,15,2,X); last=[e[0][-1] for e in E]
    print('  X=%2d equilibria=%d final prices=%s first prices=%s'%(X,len(E),sorted(last),[e[0][:3] for e in E]))
print('\nC. lottery (sunspot) equilibria for b=30 s=20 k=10 c=2: chance pi of attack at date 1')
b,s,k,c=30,20,10,2
pm=(b-k)/(b-c); p0=b+c-pm*(b-c)
print('  largest pi = %.4f, p0 = %.3f, fall if attacked = %.3f (needs >= %d), expected fall = %.3f'%(pm,p0,p0-c,k,p0-(1-pm)*b-pm*c))
print('  afterwards, from price b: chance per date at most c/(b-c) = %.4f'%(c/(b-c)))
print('\nD. news with s.d. sd per date, no attack unless the news alone (with the foreseen fall) teaches the crowd; b=10 s=20 k=15 c=2')
Q=lambda z:.5*math.erfc(z/math.sqrt(2))
b,s,k,c=10,20,15,2
for sd in (1,3,5,8):
    h1=0.
    for _ in range(200): h1=Q((k-(c-h1*(b-c)))/sd)
    h=Q(k/sd)
    print('  sd=%d lesson at date 1: empty %.4f, with correctors %.6f; later per date %.6f; nobody stays: %s'%(sd,Q((k-s)/sd),h1,h,h*(b-c)<=c))
print('\nE. one large corrector, b=10 s=20 k=15 c=2')
import numpy as np
from scipy.optimize import minimize
def best(b,s,k,c,start,heal,N=14):
    """position path x_0..x_{N-1}, then 0. s added at date 0 iff start==0. Crowd taught exactly at date heal (None: never)."""
    def prices(x):
        base=np.array([b+(s if (t==0 and start==0) else 0) if heal is None or t<=heal else 0 for t in range(N+1)],float)
        return base-np.append(x,0)
    f=lambda z:(lambda x:-(np.sum(x*(prices(x)[:-1]-prices(x)[1:]))-c*np.sum(z)))(z[:N]-z[N:])
    con=[]
    fall=lambda z,t:(lambda p:p[t-1]-p[t])(prices(z[:N]-z[N:]))
    if start==0: rng=range(1,N)
    else: rng=range(1,N)
    for t in rng:
        if heal is not None and t==heal: con.append({'type':'ineq','fun':lambda z,t=t:fall(z,t)-k})
        elif heal is None or t<heal: con.append({'type':'ineq','fun':lambda z,t=t:k-fall(z,t)})
    bst=(-1e9,None)
    for x0 in (0.,5.,12.):
        z0=np.concatenate([np.full(N,x0),np.zeros(N)])
        r=minimize(f,z0,bounds=[(0,None)]*(2*N),constraints=con,method='SLSQP',options={'maxiter':800,'ftol':1e-10})
        viol=min([g['fun'](r.x) for g in con]+[0])
        if viol>-1e-5 and -r.fun>bst[0]: bst=(-r.fun,r.x[:N]-r.x[N:])
    return bst
v,x=best(b,s,k,c,0,None); print('  from date 0, never teaching: %.2f'%v,np.round(x[:6],2))
v,x=best(b,s,k,c,0,1); print('  from date 0, teaching at date 1: %.2f'%v,np.round(x[:6],2))
for h in (1,2,4,7):
    v,x=best(b,s,k,c,1,h); print('  arriving only after the push (price 10), teaching after %d dates: %.2f'%(h,v))
print('\nF. gradual crowd: share q(d)=min(1,a*d^2) leaves after a fall d; b=10 s=20 c=2')
for a in (.002,.0044,.01):
    def run(p0):
        ps=[p0,10.]; bb=10.
        for t in range(400):
            d=max(ps[-2]-ps[-1],0); bb*=1-min(1,a*d*d); ps.append(bb)
        return ps
    e=run(30.); w=run(12.)
    print('  a=%.4f final error: empty %.3f, with correctors %.3f; largest later fall %.3f (<= bill 2)'%(a,e[-1],w[-1],max(w[i]-w[i+1] for i in range(1,400))))
