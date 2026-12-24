"""Stationary public probability of beliefs with max(p,1-p) >= p0 in the free-boundary solution, benchmark rent; refinement in the grid."""
import numpy as np
from laws import run,dawsn
k=.1**.5;G,d,T=.672858280331,1.645985806381,1.1871199627;c=1-k
for N in (20001,80001):
    t=T*np.linspace(1e-5,1,N); q,z,D,y=run(k,G,d,T,t); b=2/q-k; g=b*z/q**2; s=2/q-1; w=1/(g*b)
    I=lambda f:np.r_[0,np.cumsum(.5*(f[1:]+f[:-1])*np.diff(t))]
    e=I(s*w); n=np.exp(e-e[-1])/(g*b)          # p-density n(p)=exp()/g^2, times |dp/dtau|=g/b
    M=I(n)+n[0]*t[0]; e1=-D[-1]/2/c; h=np.linspace(0,e1,N); f=np.exp(h*h-e1*e1)/g[-1]; H=np.sum(.5*(f[1:]+f[:-1])*np.diff(h))
    print(N,[(p0,round(float(np.interp(1/p0,q,M)/(M[-1]+H)),6)) for p0 in (.997,.998,.999,.9)])
