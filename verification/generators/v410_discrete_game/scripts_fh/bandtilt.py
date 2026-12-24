"""Best reply to dp=dQ-theta dt (Sigma=sigma_z=1): centre of the band, against the centre needed for a zero mean under exp(theta e)."""
import numpy as np
from scipy.optimize import fsolve
from scipy.optimize import brentq
def best(th,r,vk,x0):
    d=(th*th/4+r)**.5; a,b=-th/2+d,-th/2-d
    f=lambda p:(lambda al,be,A,B:[A*np.exp(a*be)+B*np.exp(b*be)-be+vk,a*A*np.exp(a*be)+b*B*np.exp(b*be)-1,A*np.exp(a*al)+B*np.exp(b*al)-al-vk,a*A*np.exp(a*al)+b*B*np.exp(b*al)-1])(*p)
    s,i,ok,m=fsolve(f,x0,full_output=1); return s,ok
for r,vk,L in ((1,.5,1.38123),(.1,.1,1.48334)):
    k=r**.5; c=1/(k*np.cosh(k*L)); x=np.array([-L,L,c/2,-c/2])
    for th in (.1,.2,.4,.8):
        x,ok=best(th,r,vk,x); al,be=x[:2]; w=be-al
        z=np.linspace(0,w,4001); m=(z*np.exp(th*z)).sum()/np.exp(th*z).sum()    # zero mean: alpha=-m
        print("r %g vk %g theta %.1f: best reply [%.4f, %.4f] centre %+.4f; zero mean needs centre %+.4f (ok %d)"%(r,vk,th,al,be,(al+be)/2,w/2-m,ok))
