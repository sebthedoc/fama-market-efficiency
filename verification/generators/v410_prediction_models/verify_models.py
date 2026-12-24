"""Checks for prediction_models.tex: algebra by exact rationals, computed remarks in floating point. No market data."""
from fractions import Fraction as Q
import random, numpy as np
from scipy.integrate import quad
random.seed(3);bad=0
def ok(n,c):
    global bad;bad+=not c;print('ok  ' if c else 'FAIL',n)
a1=a2=a3=a4=True
for _ in range(300):
    l=Q(random.randint(1,400),random.randint(1,60));y=l+1;b=1/y;K=l+1
    G=l*l+2*l+2;c=l*(G-l*l/3);N=l**3/3+l*l+2*l+2;n=l*l/2+l+1;Np=l*l+2*l+2;np_=l+1
    a1&=c==Q(2,3)*(y**3-1) and G-c*b==y*y/3+1+Q(2,3)*b==N/K and (G-c*b)*3*b*b==1+3*b*b+2*b**3
    ND=l*l+4*l+6;nD=l+2;D2,D1,l2,l1=ND*K-N,nD*K-n,Np*K-N,np_*K-n
    a2&=(D2,D1,l2,l1)==(Q(2,3)*l**3+4*l*l+8*l+4,l*l/2+2*l+1,Q(2,3)*l**3+2*l*l+2*l,l*l/2+l)
    a3&=D2*l1-l2*D1==l*(l**3/3+Q(7,3)*l*l+4*l+2) and (D2-l2)/K**2==2*(l+2)/K and (D1-l1)/K**2==1/K
    a4&=(Np*K+N)*n-2*N*K*np_==-(2*l+2*l*l+l**3/3)
ok('least error, dual value and ratio (exact)',a1);ok('four derivatives (exact)',a2);ok('cross product and differences (exact)',a3);ok('derivative of kappa (exact)',a4)
# (tp:eq:single): first-order condition of a m2+phi s^2/(2K) with s^2=2 (lambda cancels)
from scipy.optimize import minimize_scalar
a,phi=.013,.4;D=1.3;f=lambda K:a*(K*K/3+D*D+2*D**3/(3*K))+phi/K
K=minimize_scalar(f,bounds=(D,50),method='bounded',options=dict(xatol=1e-10)).x;ok('single-trader law',abs(K**3-D**3-1.5*phi/a)<1e-3*K**3)
# mean reversion: eta for infinitesimal changes. d E e^k = Cov(e^k, score); the scores (e-l)+ for the cap and
# 1{e>l} for the charge live in the tail, so the covariance is a tail integral without cancellation, also at (2,8).
def eta(a,l):
    q=lambda f,u,v:quad(f,u,v,epsabs=0,epsrel=1e-12,limit=300)[0]
    d=lambda e:np.exp(-a*e*e/2); W=12/np.sqrt(a+.1)
    # tail density relative to its value at l
    t=lambda x:np.exp(-a*l*x-a*x*x/2-x)
    T=lambda f:q(lambda x:f(l+x,x)*t(x),0,W); E0=d(l)
    Z=q(d,0,l)+E0*T(lambda e,x:1); m=[(q(lambda e:e**k*d(e),0,l)+E0*T(lambda e,x:e**k))/Z for k in(1,2)]
    r=[]
    for sc in(lambda x:x,lambda x:1.): r.append(T(lambda e,x:(e*e-m[1])*sc(x))/m[1]/(T(lambda e,x:(e-m[0])*sc(x))/m[0]))
    return r
cnt=0
for a in(.01,.1,.5,2):
    for l in(.25,1,4,8):
        x,y=eta(a,l);cnt+=x>y;print(f'  a={a} l={l}: cap {x:.3f} charge {y:.3f}')
ok(f'cap above charge in {cnt} of 16',cnt==16)
# outside traders: exponential gaps, region integrals; rise in mean square per unit of volume lost
P=lambda u,v:np.exp(-u)-np.exp(-v)
J=lambda u,v,s:quad(lambda z:(z-s)*np.exp(-z),u,v)[0]
cap=2*J(.25,2.05,.05)/P(.25,2.05);ch=2*(.2*P(.2,.25)+2*np.exp(-2.05))/(P(.2,.25)+np.exp(-2.05));print('  outside traders',round(cap,3),round(ch,3));ok('1.687 and 3.15',abs(cap-1.687)<1e-3 and abs(ch-3.15)<5e-3)
print('failures',bad)
raise SystemExit(0 if not bad else 1)
