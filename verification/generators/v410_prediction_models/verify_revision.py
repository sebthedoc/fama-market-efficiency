"""Own check of the check and the effect sizes. Floating point; exact polynomials; no market data."""
import numpy as np
F=0
def ok(n,c):
    global F; F+=not c; print('ok  ' if c else 'FAIL',n)
P=np.polynomial.Polynomial
# Statement B, D=1, l=threshold, K=l+1: m1=n/K, m2=N/K
K=P([1,1]);N=P([2,2,1,1/3]);n=P([1,1,.5]);ND=P([6,4,1]);Nl=P([2,2,1]);nD=P([2,1]);nl=P([1,1])
capV,capm,chV,chm=ND*K-N,nD*K-n,Nl*K-N,nl*K-n
d=capV*chm-chV*capm
print('cap/charge cross product coefficients',np.round(d.coef,4)); ok('ratio contrast positive in B for all l>0',np.all(d.coef>-1e-12))
for x in(.3,1.,4.,9.):
    rc,rf,mid=capV(x)/capm(x),chV(x)/chm(x),2*N(x)/n(x)
    ok(f'l={x}: charge {rf:.3f} < 2 m2/m1 {mid:.3f} < cap {rc:.3f}',rf<mid<rc)
    h=1e-6;v=lambda D,l:(l**3/3+D*l*l+2*D*D*l+2*D**3)/(l+D);m=lambda D,l:(l*l/2+D*l+D*D)/(l+D)
    ok('  finite differences',abs((v(1+h,x)-v(1-h,x))/(m(1+h,x)-m(1-h,x))-rc)<1e-4 and abs((v(1,x+h)-v(1,x-h))/(m(1,x+h)-m(1,x-h))-rf)<1e-4)
print('Quantiles of |e| in B per unit K (reader P0-1), l/D=4: cap, charge')
def Q(q,D,l):
    k=l+D; return q*k if q*k<=l else l+D*np.log(D/(k*(1-q)))
h=1e-6
for q in(.25,.5,.9,.99): print(q,round((Q(q,1+h,4)-Q(q,1-h,4))/(2*h)*25/5,3),round((Q(q,1,4+h)-Q(q,1,4-h))/(2*h)*25/5,3))
print('Substitution (reader P1-3): exponential gaps, A(phi .2,C), B(phi 2, no cap); rise in mean e^2 per volume and per mean|e|')
z=-np.log1p(-(np.arange(4000000)+.5)/4000000)
r=lambda pa,C,pb:np.minimum(np.where(z<pa,z,np.where(z<pa+C,pa,z-C)),np.maximum(pb,0))
for C in(.05,.1,1.):
    r0=r(.2,C,2.);a=r(.2,C-.005,2.);b=r(.205,C,2.005)
    f=lambda y:((y**2-r0**2).mean()/(y-r0).mean()); print(C,'cap %.3f charge %.3f'%(f(a),f(b)))
print('EFFECT SIZES in B: log change of mean e^2 and mean |e| when the cap is cut 25% (D up by 1/3); eta = ratio')
print(' b    competitive: dln m2 dln m1 eta | single trader: dln m2 dln m1 eta | same dln m1 by charge: dln m2 eta')
from scipy.optimize import brentq
for b in(.8,.5,.3,.2,.1):
    l=1/b-1;D=4/3;g=lambda D,l:(np.log(v(D,l)/v(1,1/b-1)),np.log(m(D,l)/m(1,1/b-1)))
    A=g(D,l);L03=(1/b)**3-1;B=g(D,max(0,(D**3+L03)**(1/3)-D))
    l2=brentq(lambda y:g(1,y)[1]-A[1],l,60*l+60);c=g(1,l2)
    print(b,*('%.3f'%y for y in(A[0],A[1],A[0]/A[1],B[0],B[1],B[0]/B[1],c[0],c[0]/c[1])))
    ok(' eta: cap > 2 > charge',A[0]/A[1]>2>c[0]/c[1] and B[0]/B[1]>2)
print('EFFECT SIZES in C, exponential gaps, phi=0.5: cap C cut 25%, charge with the same rise in mean |e|')
print(' b    dln m2 dln m1 eta | charge: dln m2 eta')
rr=lambda p,C:np.where(z<p,z,np.where(z<p+C,p,z-C))
z=z[::40]
for b in(.5,.3,.2,.1):
    C=-np.log(b)-.5;r0=rr(.5,C);r1=rr(.5,.75*C)
    p2=brentq(lambda p:rr(p,C).mean()-r1.mean(),.5,40);r2=rr(p2,C)
    L=lambda y:np.log((y**2).mean()/(r0**2).mean());q=np.log(r1.mean()/r0.mean())
    print(b,*('%.3f'%y for y in(L(r1),q,L(r1)/q,L(r2),L(r2)/q))); ok(' cap > charge',L(r1)>L(r2))
print('failures',F)
raise SystemExit(0 if not F else 1)
