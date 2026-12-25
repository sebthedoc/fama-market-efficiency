"""Section 3, second proof: two ceilings for a share worth 90 or 110 that switches once a year (a=2, Sigma=4, sz=1, J=1, D=2, n=2)."""
from math import log,sqrt
from scipy.optimize import minimize_scalar as m
for d in (5.5,3.5,2.1,1.2,.6,.1,.01):
    V=(d/10)**2; f=lambda l:sqrt(2*(V+4*10**l)*log(1+2/10**l)); r=m(f,bounds=(-12,2),method='bounded',options=dict(xatol=1e-10))
    print('error %.2f dollars: squared error %.2f, shifted logarithm %.2f'%(d,sqrt(4-4*V),r.fun))
