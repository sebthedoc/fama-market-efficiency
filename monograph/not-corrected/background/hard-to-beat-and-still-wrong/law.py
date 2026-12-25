"""Numbers of the section on the law for knowledge in parts: closed form, a check against the equation of the
equilibrium, the example, the table and the data of the figure. Runs in a few seconds."""
import numpy as np
from scipy.optimize import brentq
def law(y,m):                      # a=1, V0=1
    th=1-1/m; kap=np.sqrt((y-1)*(y+1)**2/4); v=(3*y+1)/(y+1)**2; z=np.sqrt(th)/(m*kap)
    V=1-(np.sqrt(z*z+1-th*v)-z)**2
    return V, 2*z*np.sqrt(1-V), kap    # V/V0, 2k/V0, kappa/a
def at_rent(K,m):
    f=lambda u: np.log(law(1+np.exp(u),m)[1])-np.log(K)
    return law(1+np.exp(brentq(f,-12,32)),m)[0]
# 1. check: solve the cubic on the axis, test |E|^2=A+kap^2|E/(E+g)|^2, and the two errors from the spectrum
def check(y,m):
    V,K,kap=law(y,m); th=1-1/m; eta=(3*y+1)/(2*np.sqrt(y)); g=np.sqrt(y)*(y-1)/2; e0=np.sqrt(y)
    u=(np.arange(40000)+.5)/40000; wt=2*u; w=1/np.tan(np.pi/2*u**2)   # Poisson weight in the angle, dense at high w
    A=1+w*w
    # roots of E^3-eta E^2+A E+A g=0, the one with positive real part and largest modulus continuous from infinity
    C=np.zeros((len(w),3,3),complex); C[:,0,0]=eta; C[:,0,1]=-A; C[:,0,2]=-A*g; C[:,1,0]=1; C[:,2,1]=1
    r=np.linalg.eigvals(C); idx=w
    lhs=abs(r)**2; rhs=A[:,None]+kap**2*abs(r/(r+g))**2
    ok=np.where((r.imag>0),abs(lhs/rhs-1),9); j=ok.argmin(1); E=r[np.arange(len(idx)),j]
    psi=kap**2*abs(E/(E+g))**2/A
    Vi=th*(1-np.exp(-np.mean(wt*np.log1p(1/psi)))); Vs=1-np.exp(-np.mean(wt*np.log1p(th/psi)))
    return ok.min(1).max(), E.real.min(), Vs/V-1, Vi/(V-K)-1
print('check: worst error in the equation, least real part, V and V_i from the spectrum against the closed form')
for y,m in((3,2),(9,2),(99,10),(99,2)): print(y,m,*('%.1e'%q for q in check(y,m)))
print('example y=99 m=10'); V,K,kap=law(99,10); print('kappa',kap,'v',298/1e4,'V',V,'2k',K,'ratio',V/K,'root V and root 2k in per cent of 30:',30*V**.5,30*K**.5)
V,K,kap=law(9,2); print('y=9 m=2',kap,V,K,V/K,30*V**.5,30*K**.5)
print('table: sqrt(V) in per cent if sqrt(V0)=30, by lead sqrt(2k)')
for m in(1,2,3,5,10,30): print(m,[('%.2f'%(30*at_rent((l/30)**2,m)**.5) if m>1 else '%.2f'%l) if m==1 or (l/30)**2<1/m else 'none' for l in(5,2,1,.5,.2)])
print('leading term at lead 1:',[round(30*(1.190551*((m-1)/900)**(2/3))**.5,2) for m in(2,10)])
print('ratio to leading term',[(m,K,round(at_rent(K,m)/(3/2**(4/3)*((m-1)*K)**(2/3)),4)) for m in(2,10) for K in(1e-3,1e-5,1e-7)])
for m in(2,10):
    with open(__file__.replace('law.py',f'fig_m{m}.dat'),'w') as f:
        for l in np.geomspace(.03,30/np.sqrt(m)*.995,50): f.write('%.5f %.5f\n'%(l,30*at_rent((l/30)**2,m)**.5))
