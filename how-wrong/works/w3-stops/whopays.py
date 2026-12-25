"""Checks two remarks of Sections 7 and 8. Units: Sigma = nu = sigma_z = 1.
1. The correctors gain what the holders of mistaken positions lose, while the price comes round and when positions are paid.
2. Free entry: squared error v of those who look ahead and of those judged at every moment, at the same bill x = g chi/nu.
"""
import numpy as np
from math import sqrt
rng=np.random.default_rng(3)
n,burn,steps,dt=20000,3000,3000,.004
print('1. r; gain while the price comes round: correctors, holders, eta beta V; when paid: correctors, holders, nu beta V')
for r in(.8,.5):
    b=r/sqrt(1-r*r);V=(1-r)/r
    e=rng.normal(0,sqrt(V),n);M=-b*e+rng.normal(0,.3,n);a=np.zeros(4)
    for i in range(burn+steps):
        dW,dZ=sqrt(dt)*rng.normal(size=(2,n))
        dp=r*(e*dt+dW+dZ/b)
        if i>=burn:a+=[(b*e*dp).mean(),(M*dp).mean(),(b*e*e).mean()*dt,(M*e).mean()*dt]
        e=e+dW-dp;M=M-M*dt+dZ
    a/=steps*dt
    print(f'   {r}; {a[0]:.3f} {a[1]:.3f} {r*b*V:.3f}; {a[2]:.3f} {a[3]:.3f} {b*V:.3f}')
def root(f,x):
    lo,hi=1e-9,1e9
    for _ in range(200):
        m=sqrt(lo*hi)
        if f(m)<x:lo=m
        else:hi=m
    return m
def ahead(v):
    r=1/(1+v);return (1-r-r*r+sqrt(2-r*r))/(1+r)
moment=lambda v:v*(2+v)**2/(2*(1+v)**2)
print('2. x; v of those who look ahead; v of those judged at every moment')
for x in(.06,.5,1,2,3):
    print(f'   {x}; {root(ahead,x):.4f}' if x<1+sqrt(2) else f'   {x}; none',f'; {root(moment,x):.4f}')
