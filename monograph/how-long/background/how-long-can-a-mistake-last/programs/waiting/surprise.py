"""Exit by surprise at rate 1/T, no news (units nu=1). Newton on a grid for f=ln Phi:
f''+f'^2-z f'-beta(z/2-f')^2+B xi-dl+dl e^-f=0, E e^f=1. gamma=None is CARA: f''=z^2/4-xi+dl-dl e^-f."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from math import *
def solve(Ts,g,Z,n):
    be=1. if g is None else 1-1/g; B=1. if g is None else g-1
    z=np.linspace(0,Z,n);h=z[1]; w=2*np.exp(-z*z/2)/sqrt(2*pi)*h; w[0]/=2
    D1=sp.diags([-np.ones(n-1),np.ones(n-1)],[-1,1]).tolil()/(2*h); D1[0,:]=0; D1[-1,:]=0
    D2=sp.diags([np.ones(n-1),-2*np.ones(n),np.ones(n-1)],[-1,0,1]).tolil()/h**2
    D2[0,1]=2/h**2; D2[-1,-2]=2/h**2; D1=D1.tocsr();D2=D2.tocsr()
    edge=np.zeros(n);edge[-1]=1
    f=-np.log(1+be*z*z*Ts[0]/4/(1+4*Ts[0]*0+1));xi=.25/(1 if g is None else g);out={}
    for T in Ts:
        dl=1/T
        for it in range(200):
            p=D1@f+edge*(-2/Z)
            r=D2@f+edge*2/h*(-2/Z)+p*p-z*p-be*(z/2-p)**2+B*xi-dl+dl*np.exp(-f)
            J=D2+sp.diags(2*p-z+2*be*(z/2-p))@D1-sp.diags(dl*np.exp(-f))
            m=w*np.exp(f)
            K=sp.bmat([[J,sp.csr_matrix(np.full((n,1),B))],[sp.csr_matrix(m),None]],format='csc')
            s=sla.spsolve(K,-np.append(r,m.sum()-1)); a=min(1,1/np.abs(s[:-1]).max())
            f=f+a*s[:-1];xi+=a*s[-1]
            if np.abs(s).max()<1e-9:break
        else: print('no convergence',T,flush=True);break
        out[T]=xi
    return out
Ts=[10**(k/8) for k in range(-8,97)]
for g,Z in ((None,24.),(3.,24.),(9.,24.)):
    a=solve(Ts,g,Z,2401);b=solve(Ts,g,Z*.8,3841)
    print('gamma',g,'| T, pay on two grids'+('' if g else ', sqrt(ln T/3), ratio'))
    for T in Ts:
        if T in a and T in b and abs(log10(T)-round(log10(T)))<1e-9:
            s=sqrt(max(log(T),1e-9)/3);print('  %.0e %.4f %.4f'%(T,a[T],b[T]),'' if g else '%.3f %.3f'%(s,a[T]/s))
    # speeds 5 for the table
    c=solve([10**(k/8) for k in range(-8,6)]+[5.],g,Z,2401); print('  T=5',c.get(5.),flush=True)
