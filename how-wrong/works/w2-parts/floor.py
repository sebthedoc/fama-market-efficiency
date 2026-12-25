"""Numbers of the section on the floor for all rules. Runs in a second."""
import numpy as np
from scipy.optimize import brentq
def floor(V0,K,n): return brentq(lambda V:V-K*n*max(1-n*V/V0,0)/(1-V/V0),1e-12,V0/n)
V=.0003780771394293819*900
for K,l in((V,'example of the law, lead %.3f'%V**.5),(1.,'lead 1')): print(l,'floor root',floor(900,K,10)**.5,' without reversion',(10*K)**.5)
print('lead 1, parts 10, 30, 100:',[round(floor(900,1,n)**.5,2) for n in(10,30,100)],' ten parts, lead .5 and .2:',[round(floor(900,l*l,10)**.5,2) for l in(.5,.2)])
print('two parts, lead 1',floor(900,1,2)**.5)
s=np.array([1/4,1/4]+[0]*0); print('sizes: one part of 64, 36 of 1:',(8+36)**2/100, 'four equal',16/4)
print('two bounds at c=1/2, eps=.1498:',2*np.log(1/(4*.1498)),1/(1-.1498**2))
def best(N):
    o=0
    for c in np.linspace(.05,1.5,2000):
        e=np.linspace(1e-4,c/2,4000); a=np.log(c/(2*e))/c; d=1-(N-1)/N*e*e/c; o=max(o,np.maximum(a,np.where(d>0,1/np.maximum(d,1e-9),1e9)).min())
    return o
print('lower bounds',[(N,round(best(N),4)) for N in(2,3,5,10,20,100,1000)])
print('rent form, factor on 2kn:',[(N,((N-1+np.sqrt(1+.022*N))/N)**2) for N in(2,10,100)])
print('block rule',[(N,np.ceil(np.log2(N))**2/2+2*np.log(1+2*N)) for N in(2,100,1000)])

# announced rule: each orders the public's error about her part times a gain h0 (sum) or h1 (n-1 differences), signs alternating fast;
# together they cover their costs with the best capacity. a=1/2, sigma_z=1, V0=900.
from scipy.optimize import minimize_scalar
def announced(l,n,V0=900.):
    q=V0/n; P=lambda h:(-1+np.sqrt(1+4*h*q))/(2*h)
    def slack(V,u):
        P0=V/n; h0=(q-P0)/P0**2; h1=h0*np.exp(2*u); return V0-V-l*l*(P0+(n-1)*P(h1))*(h0+(n-1)*h1)
    best=lambda V:-minimize_scalar(lambda u:-slack(V,u),bounds=(-4,2),method='bounded').fun
    return brentq(best,1e-6*l*l,V0*.999)
for n,l in((2,1),(10,1),(10,.5),(10,.2)): print('announced rule, floor: parts',n,'lead',l,round(announced(l,n)**.5,2),round(floor(900,l*l,n)**.5,2))
