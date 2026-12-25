# Median time to half at phi=1 without a bill, own solver (pde.py), common antithetic noise.
import numpy as np
from pde import march
from scipy.interpolate import RectBivariateSpline as RB
LP=np.linspace(np.log(.02),0,200);o=march(0.,np.exp(LP),n=281);P=sorted(k for k in o if k!='break');a=o[P[0]][0];ya=np.log(a);lp=np.log(P)
R=RB(lp,ya,np.array([o[p][1]/p for p in P]),kx=1,ky=3);Sg=RB(lp,ya,np.array([o[p][2] for p in P]),kx=1,ky=3)
h=.001;M=20000;n=1000;g=np.random.default_rng(5);Z=g.normal(size=(n,M//2)).astype('f4')
for a0 in(.4,.55,.7,.9,1.1):
    y=np.full(M,np.log(a0));e0=R.ev(0.,np.log(a0));half=np.full(M,np.nan)
    for j in range(n):
        t=j*h;q=R.ev(np.full(M,-t),y);e=np.exp(-t)*q;half[np.isnan(half)&(e<e0/2)]=t
        L=(np.exp(-t)-e)/np.exp(y)*Sg.ev(np.full(M,-t),y);z=np.concatenate([Z[j],-Z[j]]);y=y+.5*L*L*h-L*np.sqrt(h)*z
    print("a",a0,"median time to half %.4f"%np.nanmedian(half),"share done",1-np.isnan(half).mean(),flush=True)
