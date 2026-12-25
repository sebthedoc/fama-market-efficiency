"""A kind of n things. Values: random walks, sd s a year each, correlation rv. Chance orders: correlation ro. Takers price as if each thing had a knower.
Steady state: price steps dP = L dy with L Cy L = Cv (symmetric case: common and own direction apart). Nobody knows: dy = chance orders only.
Part 1: joint movement of prices for independent orders (ro=0). Part 2: chance g after the first showings, and what the others do."""
import numpy as np
rng=np.random.default_rng(5); s=.3; b=3.
def sim(n,rv,ro,T=10,N=3000,m=50):
    vc,vo=s*s*(1+(n-1)*rv),s*s*(1-rv); yc,yo=1+(n-1)*ro,1-ro
    lc,lo=(vc/yc)**.5,(vo/yo)**.5
    P=np.zeros((N,n)); S=[]
    for i in range(T*m):
        z=rng.standard_normal((N,n))*(yo/m)**.5+rng.standard_normal((N,1))*(ro/m)**.5
        zb=z.mean(1,keepdims=True); d=lc*zb+lo*(z-zb); P+=d; S.append((d*d).mean()); 
        if i==0: pass
    c=np.corrcoef(P.T)[np.triu_indices(n,1)].mean()
    return (np.mean(S)*m)**.5,c,P.std(),P.mean(1).std()
print("1. n, corr of values believed, corr of orders -> movement a year, corr of prices, error against best estimate at 10 y: one thing, whole kind")
for n,rv,ro in((20,0,0),(20,.5,0),(20,.5,.5),(20,.5,.1),(20,.8,0),(20,0,.5)): print(n,rv,ro,[round(float(x),3) for x in sim(n,rv,ro)])
print("2. all prices = g*wandering W. A kind without knowers, corr rv=.5; thing 1 is shown after a years, then thing 2,... at the same date")
q=s/b  # gap variance if somebody knows
def end(a,g0,rv=.5,n=20,N=200000):
    va=s*s*a; e2=s*s*(a-np.tanh(s*b*a)/(s*b)); q=(s/b)*np.tanh(s*b*a)
    c=rng.standard_normal((N,1)); W=(e2**.5)*(rv**.5*c+(1-rv)**.5*rng.standard_normal((N,n)))
    c2=rng.standard_normal((N,1)); V=va**.5*(rv**.5*c2+(1-rv)**.5*rng.standard_normal((N,n)))   # truth, unrelated to W
    out=[]
    for k in(1,2,3,5,10):
        def ll(R,v):   # normal, k things, equal correlation rv, variance v
            sm=R[:,:k].sum(1); ss=(R[:,:k]**2).sum(1); o=1-rv; t=1+(k-1)*rv
            return -.5*(k*np.log(v)+(k-1)*np.log(o)+np.log(t))-.5/v*(ss/o-rv*sm**2/(o*t))
        D=ll(V-W,q)-ll(V,va); g=1/(1+(1-g0)/g0*np.exp(-np.clip(D,-500,500)))
        hi=W.mean(1)>1.0*W.mean(1).std()   # kinds that stand high
        out.append((k,round(float(np.median(g)),3),round(float(g.mean()),3),round(float(g[hi].mean()),3),round(float((g<g0/2).mean()),3)))
    return out
for a in(2,5,10):
    for g0 in(.5,.9,.99): print("years",a,"g0",g0,"(showings, median g, mean g, mean g for kinds that stand high, chance that g has halved)",end(a,g0))
print("3. size of rise: g*error at one sd and two sd for s and years since start, whole kind rv .5, factor on the price")
for s_ in(.3,.6,.9):
    print(s_,[(a,round(float(np.exp(.9*s_*(.5*a)**.5)),1),round(float(np.exp(2*.9*s_*(.5*a)**.5)),1)) for a in(2,5,10)])
print("4. error by age, s=.3 b=3: value moved unseen, orders for nothing, both; and where somebody knows")
for a in(1,3,5,10):
    x=s*s*a;y=s*s*(a-np.tanh(s*b*a)/(s*b)); print(a,round(x**.5,2),round(y**.5,2),round((x+y)**.5,2),round(((s/b)*np.tanh(s*b*a))**.5,2))
print("5. mean wait up to which one thing pays a corrector: T < c^2/(2 r F), c=.446; limit on a lasting error e/s with and without the risk of the showing")
for F in(.0025,.01,.02):
    for r in(2,4): print("bill",F,"risk aversion",r,"T max",round(.446**2/(2*r*F),1),[(T,round(T*(2*r*F)**.5,2),(round(T*(4*r*F/(1-2*r*F*T))**.5,2) if 2*r*F*T<1 else None),"N:",round(T**.5,2)) for T in(1,5,10,20)])
