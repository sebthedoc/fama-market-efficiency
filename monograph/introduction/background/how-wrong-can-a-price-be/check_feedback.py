# Section 3.2: a push, followers who buy after rises, and a pull that takes back a share p of the gap each month.
# g[t+1]=g[t]+b*(g[t]-g[t-1])-p*g[t]. Roots of z^2-(1+b-p)z+b=0 have product b, so the border is b=1 for every 0<p<2(1+b).
import cmath,sys
from math import sqrt
def path(b,p,push=10.,n=60):
    g=[0.,push]
    for _ in range(n-1): g.append(g[-1]+b*(g[-1]-g[-2])-p*g[-1])
    return g
def roots(b,p):
    s=1+b-p; r=cmath.sqrt(s*s-4*b); return max(abs((s+r)/2),abs((s-r)/2))
def grow(push,b0=.5,j=.02,cap=1.2,p=.03,n=60):
    # the more the price has risen, the more people follow it: b=b0+j*gap, never above cap
    g=[0.,push]; bs=[b0]
    for _ in range(n-1):
        b=min(cap,b0+j*max(g[-1],0)); bs.append(b); g.append(g[-1]+b*(g[-1]-g[-2])-p*g[-1])
    return g,bs
if __name__=='__main__':
    for p in (.01,.03,.1,.5): print('largest root, p',p,[(b,round(roots(b,p),4)) for b in (.5,.9,.99,1,1.01,1.1)])
    for b in (0,.5,.8,.9,1.05):
        g=path(b,.03); print('A b',b,'top',round(max(g[:61]),1),'month',g.index(max(g[:61])),'low',round(min(g[:61]),1),'end',round(g[60],1))
    for q in (5,8,10,12,14,16,18,20,22,25):
        g,bs=grow(float(q)); print('B push',q,'top',round(max(g),1),'month',g.index(max(g)),'x',round(max(g)/q,2),'low',round(min(g),1),'b max',round(max(bs),2),'end',round(g[60],1))
    f=lambda w,m:w*w*m*m/(1+w*m*m)
    for w,m in ((.1,.15),(.1,.5),(.3,1),(.5,1),(.5,2)): print('likeness w',w,'m',m,round(f(w,m),5),'shared error over own',round(sqrt(f(w,m)),3))
