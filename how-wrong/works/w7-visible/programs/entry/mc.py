"""Simulation of the equilibrium: pay after the bill must be 0 for the best plan and below 0 for others."""
import numpy as np
from entry import *
g=3.;nu=.23;w=.16;P=.3;x=.02;b=g-1;s=sqrt(2*nu)*P
zz=np.linspace(0,8,8001);k=2*sqrt(g*x/nu);zs,_,E=eq(k,w/sqrt(2*nu)/P)
E=E*P;p=np.gradient(E,zz*P);h=.002;n=int(3/h);rng=np.random.default_rng(3);M=40000
f=rng.normal(size=M)*P;f0=f.copy();L=np.zeros((4,M));ff=lambda f:np.sign(f)*np.interp(abs(f),zz*P,E)
for _ in range(n):
    pp=np.interp(abs(f),zz*P,p);Sg=w*w+s*s*pp**2;ins=abs(f)>zs*P
    th=np.sign(f)*np.sqrt(2*x/(g*Sg))
    dB=rng.normal(size=M)*sqrt(h);dW=rng.normal(size=M)*sqrt(h)
    f1=f-nu*f*h+s*dB;dG=-(ff(f1)-ff(f))-w*dW
    for i,(t,hold) in enumerate(((th*ins,ins),(1.6*th*ins,ins),(.5*th*ins,ins),(th*(abs(f)>.6*zs*P),abs(f)>.6*zs*P))):
        L[i]+=t*dG-.5*t*t*Sg*h-x*hold*h
    f=f1
for i,nm in enumerate(('best','1.6 x','0.5 x','comes in too early')):
    X=np.exp(-b*L[i]);print(nm,'sure gain over 3 years per cent %.3f +- %.3f'%(-100*log(X.mean())/b,100*X.std()/sqrt(M)/X.mean()/b))
print('band edge',zs*P,'time present',(abs(f)>zs*P).mean())
