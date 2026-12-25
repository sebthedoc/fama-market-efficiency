"""Pay of a small corrector who is judged at every moment, value never shown. Units Sigma=nu=sigma_z=1; pay times g/nu.
She holds the n that is best for n*eta*e-(g/2)n^2*Sigma just then, so her pay is eta^2 V/(2 g Sigma). Compare v/(2(1+v)^2).
A. from a simulated market (public filter in short steps); B. the top of the formula, and the largest risk of a group."""
import random
from math import sqrt
random.seed(5)
def sim(r,dt=.004,T=6000):
    b=r/sqrt(1-r*r); n=int(T/dt); mu=p=M=0.; s=sqrt(dt); g=1.; tot=se=0.; J=0.
    # the public sees J=M+b*(mu-p) and p; the surprise of the record moves the price by the share r
    for i in range(n):
        e=mu-p; dW=random.gauss(0,s); dZ=random.gauss(0,s)
        dp=r*(e*dt+dW+dZ/b)
        N=r*e/g                                  # best position for the mean and variance of the moment
        tot+=N*dp-g/2*N*N*dt; se+=e*e*dt         # variance rate of the price is 1
        mu+=dW; p+=dp
    return se/T,tot/T
f=lambda v:v/(2*(1+v)**2)
print('A.   r   error: exact, simulated   pay: formula, simulated')
for r in (.8,.5,.3):
    v=(1-r)/r; a,c=sim(r); print(f'  {r}  {v:.3f} {a:.3f}   {f(v):.4f} {c:.4f}')
print('B. top %.6f at v=%.3f'%max((f(i/1000),i/1000) for i in range(1,20000)))
print('   group of the joint aversion G: G*n-condition gives R=sqrt(1-r^2):',[round(sqrt(1-r*r),4) for r in (.999,.5,.001)])
print('   two errors at the cost 0.10: %.3f %.3f'%tuple(((1/(.1*2)-2)-t*sqrt((1/(.1*2)-2)**2-4))/2 for t in (1,-1)))
