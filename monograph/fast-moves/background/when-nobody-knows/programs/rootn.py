"""Kind of n things, all with a knower or none, chance g. Even chances, value +1 or -1. Knower would trade at rate c; x=c^2 t for one thing. Nobody knows.
Evidence against a knower per thing: orders x/2 - E log cosh(a), shown value E log cosh(a), a=sqrt(x) z. Together x/2."""
import numpy as np
z=np.linspace(-9,9,20001); w=np.exp(-z*z/2); w/=w.sum()
print("x: evidence from the orders of one thing, from its shown value, ratio")
for x in(.05,.1,.25,.5,1,2,4,9):
    lc=(w*np.log(np.cosh(np.sqrt(x)*z))).sum(); print(x,round(x/2-lc,4),round(lc,4),round(lc/(x/2-lc),1))
rng=np.random.default_rng(9)
def kind(n,g0,N):
    k0=np.log(g0/(1-g0)); X=np.geomspace(.02,12,60)/ (n**.5); X=X[X<12]; y=np.zeros((N,n)); x0=0; best=(0,0,0); 
    for x in X:
        y+=np.sqrt(x-x0)*rng.standard_normal((N,n)); x0=x
        l=np.log(np.cosh(y)); D=k0-n*x/2+l.sum(1); g=1/(1+np.exp(-np.clip(D,-500,500))); e=(((g*np.tanh(y[:,0]))**2).mean())**.5
        if e>best[0]: best=(e,x,g.mean()); keep=(D.copy(),l.copy())
    # at the highest error, show m values one after another: each takes away log cosh(y_i) in expectation; draw values at random
    D,l=keep; 
    return best,D
def showings(n,g0,N,x):
    k0=np.log(g0/(1-g0)); y=np.sqrt(x)*rng.standard_normal((N,n)); v=rng.choice([-1,1],(N,n)); D=k0-n*x/2+np.log(np.cosh(y)).sum(1)
    d=np.cumsum(np.log(2/(1+np.exp(-2*v*y))),1); G=1/(1+np.exp(-np.clip(D[:,None]+d,-500,500))); m=G.mean(0); g=(1/(1+np.exp(-np.clip(D,-500,500)))).mean()
    h=np.where(m<g/2)[0]; return round(float(g),2),(int(h[0])+1 if len(h) else None)
print("g, n: highest typical error (share of spread), at x, mean belief then, showings until the mean belief has halved from there")
for g0 in(.9,.99):
    for n,N in((1,20000),(4,20000),(16,20000),(64,10000),(256,4000),(1024,1500)):
        (e,x,g),D=kind(n,g0,N); print(g0,n,round(float(e),2),round(float(x),2),round(float(g),2),showings(n,g0,N,x), "error*n^.25",round(float(e)*n**.25,2),"x*n^.5",round(float(x)*n**.5,2))
