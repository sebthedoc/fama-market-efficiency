# Ends of the range of gamma_t with rho_t > 1 in Numerical result mru:num:G1 (one insider). Root search along the stable manifold.
import sys, math; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import numpy as np
from scipy.optimize import brentq
from rtu_core import *
P=(1,0.5,0.999,4*(5e-5)**2)
st,_=stationary(P); w,V=np.linalg.eig(jacobian(P,*st)); w=w.real; i=int(np.argmin(abs(w))); mu=w[i]; v=V[:,i].real
print('stationary gamma',st[0],'mu',mu)
for eps in (1e-5,1e-6,1e-7):
  for sgn in (1,-1):
    def orbit(j):
        s=eps*abs(mu)**(-j)*sgn; g,y=st[0]+s*v[0],st[1]+s*v[1]; o=[(g,y)]
        while g<1e6:
            r=inv(P,g,y)
            if r is None: break
            g,y=r; o.append((g,y))
        return o
    if orbit(0)[-1][0]<1e4: continue
    pts=[]
    for j in np.linspace(0,1,200,endpoint=False):
        o=orbit(j)
        for k in range(1,len(o)):
            if o[k][0]>50: pts.append((o[k][0],step_data(P,o[k],o[k-1])['rho']-1,j,k))
    pts.sort(); ends=[]
    for a,b in zip(pts[:-1],pts[1:]):
        if a[1]*b[1]<0:
            k=a[3]
            f=lambda j:(lambda o:step_data(P,o[k],o[k-1])['rho']-1)(orbit(j))
            lo,hi=a[2]-0.01,a[2]+0.01
            r=brentq(f,lo,hi,xtol=1e-13); ends.append(orbit(r)[k][0])
    print('eps',eps,'ends of the range',['%.4f'%e for e in ends])
