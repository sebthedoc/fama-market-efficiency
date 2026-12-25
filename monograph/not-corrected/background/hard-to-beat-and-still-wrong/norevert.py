"""Numbers of the section on news that never reverts. Units kappa=Sigma=1. Runs in seconds."""
import numpy as np, axis as X
from scipy.special import gamma
c0=3*np.sqrt(3)*gamma(2/3)/np.pi; print('c0',c0,'root',c0**.5)
def drift(M,t):
    W=M['w']*t; c=np.where(W<1e-3,W*W/2,1-np.cos(W)*np.exp(-(np.minimum(W,1e3)/70)**4))
    lam=M['lam']; return 2*np.sum(M['W']*c/(M['a']**2+M['w']**2)*(1+lam**2-2*lam*M['b'].real))
for m in(2,10):
    M=X.market(m); th=M['th']; f=((m-1)*M['twok'])**(2/3)
    print('m',m,'2k',M['twok'],'drift/(((m-1)2k)^(2/3)(Sigma t)^(1/3)) at kappa t=10,1e3,1e5,1e7:',[round(drift(M,t)/(f*t**(1/3)),4) for t in(1e1,1e3,1e5,1e7)])
    for y in(1e4,1e6,1e8): N=X.market(m,y); print('   a/kappa %.1e'%N['a'],'2k',N['twok'],'drift at kappa t=1e3 against the limit',drift(N,1e3)/drift(M,1e3))
for m in(2,10):   # mean square of the lead q_i-p in the limit of news that never reverts, for independent parts
    M=X.market(m); s=1j*M['w']; th=M['th']; H=np.sqrt(th)/M['E']; G=M['E']/(M['E']+1)/np.sqrt(th)
    print('m',m,'lead at a=0',(M['W']*(abs((1-M['b'])/s)**2/m+th*abs((H*G-M['b'])/s)**2+abs(H-1/M['Ep'])**2)).sum(),'2k',M['twok'])
m=9; M=X.market(m); S=27.**2; kap=np.sqrt(M['th'])*S/m; print('example: kappa per year',kap)
for yr in(1,64): D=drift(M,kap*yr)*S/kap; print(yr,'years: value',27*yr**.5,'change of the error, exact',D**.5,'formula',(c0*8**(2/3)*(S*yr)**(1/3))**.5)
