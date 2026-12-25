"""The forecasts of all kinds joined, in the equilibrium of the law. Closed forms against integrals on the axis. Units Sigma=sigma_z=1, a from y with kappa=1.
D is the outer function of the public's record Y=G mu+noise; the total order is X=Y/D-noise, so its spectrum is 2-2Re(1/D) (a check that uses the phase),
and E X^2 is also int ln(1+Psi). Costs: 2k (I1+m g) = Sigma-2aV. L is the mean lead of the kinds, S/(1+S)=E L^2/2k. Runs in seconds."""
import numpy as np, axis as X
from math import sqrt
from scipy.optimize import brentq
def curve(y,m):
    th=1-1/m; v=(3*y+1)/(y+1)**2; z=2*sqrt(th)/(m*(y+1)*sqrt(y-1)); V=1-(sqrt(z*z+1-th*v)-z)**2; return V,V-th*v      # V/V0, 2k/V0
def S(y,m): rho=sqrt((1-1/(m*y))/(1-1/m)); return rho-1+2/(m*(y-1))*(rho-1/sqrt(y))
print('check: m, y | I1/g closed, by ln, by phase | int psi over g (1) | 2k(I1+mg) over Sigma-2aV (1)')
for m,y in((2,3.),(2,50.),(10,99.),(10,1e4)):
    M=X.market(m,y); w,W,g,a,th=M['w'],M['W'],M['g'],M['a'],M['th']; G=abs(M['E']/(M['E']+g))**2; psi=G/(a*a+w*w); D=M['Ep']/(a+1j*w)
    ln=(W*np.log1p(psi/th)).sum(); d=(W*2*(1-(1/D).real)).sum(); c=m*g*S(y,m)
    print('  ',m,y,'| %.5f %.5f %.5f | %.5f | %.5f'%(c/g,ln/g,d/g,(W*psi).sum()/g,M['twok']*(c+m*g)/(1-2*a*M['V'])))
print('per cent, 30 without trade: parts, lead | error V^.5 | mean lead of the kinds | lead of the best use of it | error left | public error about one part, before and in the equilibrium')
for m,l in((2,1),(10,1),(2,.2),(10,.2),(10,.5832),(10,5),(2,10)):
    y=1+np.exp(brentq(lambda u:np.log(curve(1+np.exp(u),m)[1]/(l/30)**2),-5,25)); V=900*curve(y,m)[0]; s=S(y,m)
    print('  ',m,l,'| %.2f | %.3f | %.2f | %.2f | %.1f %.1f'%(sqrt(V),l*sqrt(s/(1+s)),l*sqrt(1+1/s),sqrt(V-l*l*(1+1/s)),30/sqrt(m),sqrt(V+(m-1)*900)/m),' multiple of 2k removed %.2f, limit %.2f'%(1+1/s,m*(1+sqrt(1-1/m))))
from math import ceil,log2,log,cosh
A=lambda n:(ceil(log2(n))**2/2+2*log(1+2*n)+4)/(log(cosh(2))/2)**2
def Cn(n): c=brentq(lambda c:c**3-(n-1)*c-2,1,n+2); return (1+(n-1)*c)*(1+(n-1)/c**2)/n
print('A_n below C_n/n from about n =',next(n for n in range(1000,200000,100) if A(n)<Cn(n)),'; ten parts: C, 10 A',round(Cn(10)*10,1),round(10*A(10)))
