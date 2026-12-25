"""Known date of the showing (time 1). y = orders, Brownian for the public. Value v = h(Z), Z normal, h rising: any believed distribution.
Price P_t = E[h(y_t + sqrt(1-t) x)]. K: insider steers y_1 to Z (bridge, Back 1992). N: y is chance alone, v an independent draw."""
import numpy as np
from math import erf
rng=np.random.default_rng(11); N,m=20000,400
Phi=np.vectorize(lambda x:.5*(1+erf(x/2**.5)))
gh,gw=np.polynomial.hermite_e.hermegauss(80); gw=gw/gw.sum()
def two(p,hi,lo):
    # v=hi with chance p else lo; threshold z0
    a,b=-9.,9.
    for _ in range(80):
        c=(a+b)/2
        if 1-Phi(c)>p:a=c
        else:b=c
    return (lambda z:np.where(z>a,hi,lo)),(lambda y,t:lo+(hi-lo)*Phi((y-a)/np.sqrt(max(1-t,1e-12)))),p*hi+(1-p)*lo
def gen(h):
    f=lambda y,t:sum(w*h(y+np.sqrt(1-t)*x) for x,w in zip(gh,gw)); return h,f,float((gw*h(gh)).sum())
U=lambda z:.05-.04*Phi(z)
cases={"long shot: value 100 with chance 5%, else 20":two(.05,100.,20.),
"nearly sure: value 100 with chance 95%, else 20":two(.95,100.,20.),
"even: value 100 or 20":two(.5,100.,20.),
"growth unknown, yield uniform 1% to 5%, value 1/yield":gen(lambda z:1/U(z)),
"growth normal for a fixed time, log value sd 0.75":gen(lambda z:np.exp(.75*z))}
dt=1/m; dz=rng.standard_normal((N,m))*dt**.5; Z=rng.standard_normal(N)
yN=np.cumsum(dz,1); yK=np.zeros((N,m)); y=np.zeros(N)
for i in range(m): y=y+(Z-y)/(1-i*dt)*dt+(dz[:,i] if i<m-1 else 0); yK[:,i]=y
print("orders, sd of y at 0.5 and total variation: N",yN[:,m//2-1].std().round(3),(dz**2).sum(1).mean().round(3)," K",yK[:,m//2-1].std().round(3),(np.diff(yK,axis=1,prepend=0)**2).sum(1).mean().round(3))
for k,(h,f,mean) in cases.items():
    grid=range(9,m-1,10) if "growth" in k else range(0,m-1)
    pn=np.array([f(yN[:,i],(i+1)*dt) for i in grid])/mean; v=h(Z)/mean
    hi,lo=pn.max(0),pn.min(0); i9=[j for j,i in enumerate(grid) if (i+1)*dt<=.9][-1]; q=pn[i9]
    kk=f(yK[:,int(.9*m)-1],.9)/mean
    print("\n"+k,"| best estimate",round(mean,1))
    print(" ever above 1.5, 2, 3 times:",[round(float((hi>=x).mean()),3) for x in(1.5,2,3)]," ever below 1/1.5, 1/2, 1/3:",[round(float((lo<=1/x).mean()),3) for x in(1.5,2,3)])
    print(" at 0.9 of the wait: mean",round(q.mean(),3),"median",round(float(np.median(q)),3),"5% and 95%",np.quantile(q,[.05,.95]).round(2))
    for s,c in(("above 1.5",q>=1.5),("below 1/1.5",q<=1/1.5)):
        ck=kk>=1.5 if s=="above 1.5" else kk<=1/1.5
        if c.sum()>50: print("  standing",s,": price",round(q[c].mean(),2),"-> after showing: N",round(v[c].mean(),2)," K",round(v[ck].mean(),2),"(price",round(kk[ck].mean(),2),")")
