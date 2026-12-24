import laws, numpy as np
from scipy.optimize import fsolve
for k,x in ((.5,(.529499272,1.43116,1.19131)),(.1**.5,(.67285828,1.645985806,1.18711996))):
    L=fsolve(laws.rA,np.log(x),args=(k,),xtol=1e-14); print(k,"r=%.7f V=%.7f"%tuple(laws.quadlaw(k,*np.exp(L),'A')[i] for i in (5,0)))
    G,d,T=np.exp(L); c=1-k
    # independent quadrature: substitute t=T*x^2 near the end and use finer grids
    for N in (20001,160001):
        t=T*(np.linspace(1e-4,1,N))**2; q,z,D,y=laws.run(k,G,d,T,t); p=1/q;b=2/q-k;g=b*z/q**2;s=2*p-1; f=s/(g*b); I=np.r_[0,np.cumsum(.5*(f[1:]+f[:-1])*np.diff(t))]; n=np.exp(I-I[-1])/(g*b)
        J=lambda F:np.sum(.5*((F*n)[1:]+(F*n)[:-1])*np.diff(t))+(F*n)[0]*t[0]; e1=-D[-1]/2/c; h=np.linspace(0,e1,N); gi=G*(1-2*h*laws.dawsn(h)); m=np.exp(h*h-e1*e1)/g[-1]; H=lambda F:np.sum(.5*((F*m)[1:]+(F*m)[:-1]))*(h[1]-h[0])
        Z=J(1+0*p)+H(1+0*h); l=(J(2*g)+H(2*gi))/Z; R=(J(g/p)+H(2*gi))/Z; print("   ",N,"r=%.7f"%((J(2*g*g/p)+H(4*gi*gi))/Z/l/R))
