"""Numbers of the section on how a trader behaves. The closed form gives the memory of her order: speeds from the
imaginary part of E on the negative axis. a=1. Runs in about a second."""
import numpy as np
from scipy.optimize import brentq,minimize_scalar
def pieces(y):
    e0=np.sqrt(y); eta=(3*y+1)/(2*e0); g=e0*(y-1)/2; vs=(y-1)/(2*e0)
    f=lambda E:(E-e0)**2*(E+vs)/(E+g)
    r=minimize_scalar(lambda q:f(-g-np.exp(q)),bounds=(np.log(g)-9,np.log(g+e0)+5),method='bounded',options=dict(xatol=1e-12))
    X=np.sqrt(r.fun)                                   # largest speed
    n=200000; q=(np.arange(n)+.5)/n*np.pi; L=np.log(X); u=L*(1-np.cos(q))/2; x=np.exp(u); wt=x*L*np.sin(q)/2*np.pi/n
    # complex root of E^3-eta E^2-(x^2-1)E-g(x^2-1)=0 (from s^2=1+E^2(E-eta)/(E+g)), by Cardano
    B=1-x*x; p=B-eta**2/3; Q=-2*eta**3/27+eta*B/3+B*g; d=np.sqrt(np.maximum(Q*Q/4+p**3/27,0))
    c1=np.cbrt(-Q/2+d); c2=np.cbrt(-Q/2-d); E=eta/3-(c1+c2)/2+1j*np.sqrt(3)/2*abs(c1-c2)
    tau=-np.imag(g/(E+g))/np.pi/x*wt                    # weights of the speeds x; h(u)=sum x e^{-xu} tau
    return e0,eta,g,X,x,tau
for y in(3,9,99):
    e0,eta,g,X,x,tau=pieces(y); rho=lambda t:np.sum(x/(x-1)*np.exp(-x*t)*tau)
    print('y',y,'slowest and largest speed 1',round(X,3),'in units of g',round(X/g,3),'| total of h',tau.sum(),'closed form',(y-1)/(y+1),
      '| reaction at 0',rho(0),'total reaction',np.sum(tau/(x-1)),'closed form',2/(y+1))
    half=brentq(lambda t:rho(t)-.5,1e-9,5); print('   half of the reaction is gone after',half,'news halves after',np.log(2),'ratio',np.log(2)/half, ' reaction when the news has halved',rho(np.log(2)))
print('story: Anna 6, Bo -3; leads 1 and -.5; push 3 against .5, ratio',3/.5)
