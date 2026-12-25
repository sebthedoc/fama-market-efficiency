"""Numbers of Sections 1, 3, 4 and 11 of 'When the terms change'. Runs in a few seconds."""
from math import *
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad, solve_ivp
from scipy.linalg import solve_continuous_are
def pc(x): return '%.2f'%(100*sqrt(x))
print('A. rent such that 2k=(3 per cent)^2; typical errors in per cent')
k=.03**2/2
print(' for good',pc(2*k),' on demand, walk',pc(2*k/3),' largest gap on demand',pc(2*k))
print(' both: k2/k at the border',3.0)
print(' both contracts, price on demand twice the rent:',pc(min(2*k,2/3*2*k)),'; four times:',pc(min(2*k,2/3*4*k)))
print(' cap |x|<=1, k=0.02: in advance value two states',pc(.02),' walk',pc(2*.02**2),' on demand walk',pc(.02**2/3))
print('B. fee per person: k=2e-4 (error 2%), rho*chi so that error is')
for rc in (0,1e-9,1e-8,1e-7): print('  rho chi %.0e'%rc, pc(2*k+2*sqrt(2*rc)))
print('C. rent k=0.01*capacity: V for noise 0.5,1,2,4; Gaussian, bound (ii), two states, smooth')
def Vg(s): # a=1, Sigma=2, sigma=1, capacity s:  s^2V^2=2-2V
    return (-1+sqrt(1+2*s*s))/s**2
def Vt(s): # +-1, rate 1/2 each way: density (1-p^2)^-2 exp(-1/(s^2(1-p^2)))
    e=1/s**2; f=lambda p:(1-p*p)**-2*exp(-e*(1/(1-p*p)-1)) if abs(p)<1 else 0.
    q=lambda g:quad(g,0,1,limit=400,epsabs=1e-13)[0]
    # variable t=1/(1-p^2)-1
    h=lambda t:exp(-e*t)*(1+t)**2*.5/sqrt(t/(1+t))/(1+t)**2
    n=quad(lambda u:2*u*h(u*u),0,np.inf,limit=400)[0]; m=quad(lambda u:2*u*h(u*u)/(1+u*u),0,np.inf,limit=400)[0]
    return m/n
F=np.array([[0,1.],[-1,-2]]);C=np.array([[1.,0]])
def Vs(s): return solve_continuous_are(F.T,C.T,np.diag([0,4.]),np.eye(1)/s**2)[0,0]
for sg in (.5,1,2,4):
    r=[brentq(lambda s:V(s)-2*.01*sg*s,1e-3,1e4) for V in (Vg,Vt,Vs)]
    print('  %.1f '%sg,'%.3f'%Vg(r[0]),'%.3f'%((2*.01)**.5*(sg*sqrt(2))**.5),'%.3f'%Vt(r[1]),'%.3f'%Vs(r[2]))
print('  most by doubling the noise, beta=1:',2**(2/3),' beta=2:',2**1.)
print('D. one fact, S0=sigma=H=1, lease for H: capacity, end error, noise pays')
from numpy.polynomial.hermite import hermgauss
gx,gw=hermgauss(200); gw=gw/sqrt(pi); gx=gx*sqrt(2)
def coin(G): # information and mean variance for +-1 seen as sqrt(G)mu+N
    y=G+sqrt(G)*gx; 
    lc=np.logaddexp(0,-2*y); return log(2)-gw@lc, gw@(1-np.tanh(y))
for k in (.25,.1,.01,.001):
    z=brentq(lambda z:log1p(z)/z-2*k,1e-9,1e9); G=brentq(lambda G:coin(G)[0]-k*G,1e-6 if k<.4 else 1e-9,1e4)
    print('  k',k,' normal %.2f %.4f %.3f'%(sqrt(z),1/(1+z),2*sqrt(k*.5*log1p(z))),' coin %.2f %.4f %.3f'%(sqrt(G),coin(G)[1],2*sqrt(k*coin(G)[0])), ' mean error',2*k)
from scipy.optimize import minimize_scalar
r=minimize_scalar(lambda z:-log1p(z)/sqrt(z),bounds=(.1,50),method='bounded'); print('  ceiling',-r.fun,'at z',r.x)
print('E. one normal fact, timetable: k, mean error one, two, many(lease), end error, noise pays one, two; profit one, two')
for k in (.05,.15,.3):
    Z=lambda s:s-4*sqrt(2*k*s)+6*k+2*k*log(s/2/k); Z1=Z(1.); q=lambda s:sqrt(2*k/s)
    # dt = -(1-q)^2 dS / Z1
    m1=quad(lambda s:s*(1-q(s))**2,2*k,1)[0]/Z1
    pay1=quad(lambda s:(1-q(s))**2*sqrt(Z1)/(1-q(s)),2*k,1)[0]/Z1
    A=1/(2*k)-1; print('  ',k,'%.3f %.3f %.3f'%(m1,log(1/2/k)/A,2*k),'%.3f'%(2*k),'%.3f %.3f'%(pay1,log(1/2/k)/sqrt(A)),'%.3f %.3f'%(sqrt(Z1),(log(1/2/k)-2*(1-sqrt(2*k)))/sqrt(A)))
    z=brentq(lambda z:log1p(z)/z-2*k,1e-9,1e9); print('      many: end error %.3f, noise pays %.3f'%(1/(1+z),log1p(z)/sqrt(z)))
print('F. normal news, Sigma=1,a=1/2,k=0.1,S0=1: pays per unit of time with a lease for H; by the date',sqrt(1-4*.5*.1))
for H in (.2,1,5,50):
    a,S=.5,1.; 
    def g(s):
        r=sqrt(a*a+s*s*S); x=r*H; lc=x-log(2)+log1p(exp(-2*x))+log1p((a+s*s)/r*tanh(x)) if x<300 else x-log(2)+log1p((a+s*s)/r)
        return (lc/H-a)/(s*s)-.2
    s=brentq(g,1e-3,1e3); print('  H',H,'%.2f'%(2*.1*s))
print('G. steady normal news, timetable, a=0: V_N/2k',[ '%.2f'%(((2*N-1)/(2*N-2))**2) for N in (2,3,5,10)])
print('H. two values, a=1,k=.1,H=2: by the date with limit C: payment, mean error, information; limit')
from numpy.linalg import solve
r=sqrt(.8); h2=lambda x:-x*log(x)-(1-x)*log(1-x)
print('  limit of information %.3f'%(log(2)-h2((1+r)/2)+2*r*atanh(r)),' pays with a lease for good: see 2k*s*, s*=',end=' ')
s=brentq(lambda s:Vt(s)-.2,.1,100); print('%.2f -> %.3f per unit of time'%(s,.2*s))
print('I. share of a normal gap of variance 2k beyond sqrt(2k):',2*(1-.8413447),' and what a unit earns there / k:',2*exp(-.5)/sqrt(2*pi))
