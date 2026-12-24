"""One period, value +-1, rent K, belief ell, noise sd 1: the unique pure equilibrium,
checked against a deviation grid much finer than anything used to solve for it."""
import numpy as np
z,wz=np.polynomial.hermite_e.hermegauss(120); wz=wz/wz.sum()
sg=lambda x:0.5*(1+np.tanh(x/2))
def alpha_beta(t,l):
    L=l+t/2+np.sqrt(t)*z; q=sg(-L); return wz@q, wz@(q*q)
def H(t,l,K):
    a,b=alpha_beta(t,l)
    A=max(a-K/2,0)/(a-b); B=max(a-np.exp(-l)*K/2,0)/b
    return A+B,A,B
def solve(l,K):
    if K>=max(2*sg(l),2*sg(-l)): return 0.,0.,0.
    lo,hi=1e-14,400.
    for _ in range(200):
        m=.5*(lo+hi)
        if m-H(m,l,K)[0]>0: hi=m
        else: lo=m
    t=.5*(lo+hi); _,A,B=H(t,l,K); d=np.sqrt(t); return d,A/d,-B/d
def best_dev(l,K,d,a,b,n=20001):
    Y=np.linspace(-12,12,n); m=(a+b)/2
    L=l+d*(Y[:,None]-m+z[None,:]); P=np.tanh(L/2)@wz
    up=Y*(1-P)-K*abs(Y); um=Y*(-1-P)-K*abs(Y)
    f=lambda x,v:x*(v-np.tanh((l+d*(x-m+z))/2)@wz)-K*abs(x)
    return up.max()-f(a,1),um.max()-f(b,-1),f(a,1),f(b,-1),Y[up.argmax()],Y[um.argmax()]
if __name__=="__main__":
    print("ell   K      d        a        b       U+       U-     best gain+  gain-")
    worst=0;mono=0
    for l in [0,.5,1,2,4]:
        for K in [.01,.1,.3162,.6,.9,1.1,1.5]:
            d,a,b=solve(l,K); r=best_dev(l,K,d,a,b); worst=max(worst,r[0],r[1])
            print(f"{l:3.1f} {K:6.4f} {d:8.5f} {a:8.5f} {b:8.5f} {r[2]:8.5f} {r[3]:8.5f} {r[0]:10.2e} {r[1]:10.2e}")
            t=np.linspace(1e-6,60,6000); h=np.array([H(x,l,K)[0] for x in t]); mono=max(mono,np.diff(h).max())
    print("largest deviation gain",worst,"  largest increase of H on a grid of t",mono)
