"""Own check of the check of version 2. Floating point; no market data. Independent of check2.py."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
bad=0
def ok(n,c):
    global bad; bad+=not c; print('ok  ' if c else 'FAIL',n)
m1=lambda D,l:(l*l/2+l*D+D*D)/(l+D); m2=lambda D,l:(l**3/3+D*l*l+2*D*D*l+2*D**3)/(l+D)
r=np.linspace(0,200,200001); k=m2(1,r)/m1(1,r)**2
ok(f'kappa falls from {k[0]:.4f} towards 4/3 ({k[-1]:.4f})',np.all(np.diff(k)<0) and k[-1]>4/3)
# numerator of d kappa/d l at D=1: N'n(K)+Nn-2Nn'K, N,n polynomials
P=np.polynomial.Polynomial;N=P([2,2,1,1/3]);n=P([1,1,.5]);K=P([1,1])
c=(N.deriv()*K*n+N*n-2*N*n.deriv()*K).coef; print('numerator of dkappa/dl, coefficients',np.round(c,5)); ok('all coefficients <= 0',np.all(c<=1e-12))
eta=lambda a,b:np.log(m2(*b)/m2(*a))/np.log(m1(*b)/m1(*a))
g=np.random.default_rng(1); w1=9;w2=0;w3=9
for _ in range(20000):
    D,l=np.exp(g.normal(0,1.5,2)); f=np.exp(g.exponential(1)+1e-3)
    w1=min(w1,eta((D,l),(D*f,l)));w2=max(w2,eta((D,l),(D,l*f)))
    L03=(l+D)**3-D**3;w3=min(w3,eta((D,l),(D*f,((D*f)**3+L03)**(1/3)-D*f)))
ok(f'any size: min cap eta {w1:.4f}, single {w3:.4f}, max charge {w2:.4f}',w1>2 and w3>2 and w2<2)
print('single trader charge, matched d1, cap cut by a quarter: b, charge d2, excess')
for b in(.5,.3,.1):
    l=1/b-1;D=4/3;L03=b**-3-1;l1=(D**3+L03)**(1/3)-D;d1=np.log(m1(D,l1)/m1(1,l));d2=np.log(m2(D,l1)/m2(1,l))
    y=brentq(lambda y:np.log(m1(1,y)/m1(1,l))-d1,l,50*l+50);q=np.log(m2(1,y)/m2(1,l));print(b,round(q,3),round(d2-q,3))
print('mean reversion, competitive: small-change eta (cap, charge)')
def mom(a,M,l):
    d=lambda e:np.exp(-a*e*e/2-M*max(e-l,0)); I=lambda p:quad(lambda e:e**p*d(e),0,l,epsabs=1e-13,epsrel=1e-12)[0]+quad(lambda e:e**p*d(e),l,l+60/M,epsabs=1e-13,epsrel=1e-12,limit=200)[0]
    z=I(0);return I(1)/z,I(2)/z
for a,l in((.5,.25),(.01,8),(.1,4),(.1,1)):
    h=1e-3;A=mom(a,1,l);f=lambda B:np.log(B[1]/A[1])/np.log(B[0]/A[0]);x,y=f(mom(a,1-h,l)),f(mom(a,1,l+h));print(a,l,round(x,3),round(y,3));ok(' cap above charge',x>y)
print('C, exponential gaps: excess at matched d1, by phi')
def C(p,c):
    # closed form: moments of |g|, phi, |g|-c on the three ranges
    E=np.exp;i1=1-E(-p)*(1+p);i2=2-E(-p)*(p*p+2*p+2);q=E(-p)-E(-p-c);t=E(-p-c);return i1+p*q+t*(p+1),i2+p*p*q+t*(p*p+2*p+2)
for b in(.5,.3,.1):
    o=[]
    for p in(.05,.2,.5,1.):
        c=-np.log(b)-p
        if c<=0:o.append('n/a');continue
        A=C(p,c);B=C(p,.75*c);y=brentq(lambda y:C(y,c)[0]-B[0],p,60);o.append(round(np.log(B[1]/A[1])-np.log(C(y,c)[1]/A[1]),3))
    print(b,o)
T=lambda d2c,d1c,d2f,d1f:d2c*d1f-d2f*d1c
ok('sign trap: eta cap 2.5 < eta charge 3 but T>0',T(.25,.1,-.3,-.1)>0)
print('failures',bad)
raise SystemExit(0 if not bad else 1)
