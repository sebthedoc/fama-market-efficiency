# floating-point checks of module cv; units Sigma = sigma_z = c0 = 1
import numpy as np
from math import *
from scipy.optimize import brentq
ok=True
def chk(n,b):
    global ok; ok&=bool(b); print(("ok   " if b else "FAIL "),n)
for u in (.9,.5,.25,.1,.01):
    V0=1.0; a=1/(2*V0); k=1.5*u**3*V0; vk=sqrt(2*k); L=sqrt(3*u*V0)
    chk(f"u={u} scale identities",max(abs(vk-u*L),abs(a*L*L-1.5*u),abs(2/3*a*L**3-vk))<1e-12)
    y=np.linspace(0,20*L,400001); i=y<=L
    G1=a*np.where(i,L*L*y-y**3/3,2/3*L**3); G2=a*np.maximum(L*L-y*y,0)
    S=G2-a*y*G1+a*y*y-1.5*u*(1-u)
    chk("  pointwise inequality",S.min()>-1e-12)
    chk("  outside slack >= a rho^2",(S-a*np.maximum(y-L,0)**2)[~i].min()>-1e-12)
    s=y/L
    chk("  charge slack",(vk-G1-vk*np.maximum(1-s,0)**2).min()>-1e-12)
    for b in (.5,.2,.01):
        La=(1+b)*L; p=.5*np.maximum(La**2-y*y,0); d=np.maximum(1-s,0)
        chk(f"  psi' bounds beta={b}",(L*L*(1.25*b+d)-p).min()>-1e-12 and (L*L*(1.75*b+d*d/(2*b))-p).min()>-1e-12
            and (y*p).max()<=2/3*L**3)
    # exact value of the barrier problem min a<y^2>+vk<|x|> for the OU error
    from scipy.integrate import quad
    def f(l):
        eta=a*l*l-a*vk*l
        return quad(lambda t:exp(a*(l*l-t*t)/2)*(eta-a*t*t),0,l)[0]-vk
    l=brentq(f,vk,6*L+6*sqrt(V0)); eta=a*l*l-a*vk*l
    print(f"     barrier value {eta:.6f}; bounds {1.5*u*(1-u):.6f} .. {1.5*u+1.1*u*u:.6f}")
    chk("  barrier value above the lower bound",eta>=1.5*u*(1-u)-1e-10)
    # centred linear rules, exact Kalman values
    g=np.linspace(1e-4,.9999,20001)*V0; c=np.sqrt(1-2*a*g); be=c/g
    Y=g+(1-c)**2/(2*a); loss=1-c+vk*be*np.sqrt(2*g/pi); z=Y/(u*V0)
    chk("  linear rule: 1-m = aY",abs(1-c-a*Y).max()<1e-12)
    chk("  linear rule: loss bounds",(loss-1.5*u*(1-u)).min()>0 and
        (loss/u-(z/2+z**-.5-sqrt(3)/2*u*np.sqrt(z))).min()>0)
t=np.linspace(.01,5,1000)
chk("factorisation",abs(t*t/2+1/t-1.5-(t-1)**2*(t+2)/(2*t)).max()<1e-10)
r=2*cos(2*pi/9); chk(f"root z+={r*r:.6f}, unit constant {r*r*(2/3)**(1/3):.4f}",abs(r**3-3*r+1)<1e-12 and r*r<2.348)
chk("final constants",22/5*sqrt(5)<10 and 38/5*sqrt(5)+2/3<18)
print("ALL OK" if ok else "FAILURES")
raise SystemExit(0 if ok else 1)
