"""Numbers of the subsection on traders who bind themselves. a=1/2, Sigma=sigma_z=V0=1; a lead l in per cent means 2k=(l/30)^2. Runs in seconds."""
import numpy as np
from math import sqrt,log,exp,pi,ceil,log2,cosh
from scipy.optimize import brentq,minimize_scalar
pc=lambda V:30*sqrt(V)
# constants: C_n (simple rule), A_n (blocks and a flow), B_n (lower bound)
def cn(n): return brentq(lambda c:c**3-(n-1)*c-2,1,n+2)
def C(n): c=cn(n); return (1+(n-1)*c)*(1+(n-1)/c**2)
A=lambda n:(ceil(log2(n))**2/2+2*log(1+2*n)+4)/(log(cosh(2))/2)**2
B=lambda n:((n-1+sqrt(1+.022*n))/n)**2
# the law, from its curve
def curve(u,m):
    th=1-1/m; y=1+exp(u); v=(3*y+1)/(y+1)**2; s=2*sqrt(th)/(m*(y+1)*sqrt(y-1)); V=1-(sqrt(s*s+1-th*v)-s)**2; return V,V-th*v
def law(z,m): return curve(brentq(lambda u:log(curve(u,m)[1]/z),-10,20),m)[0]
floor=lambda z,n:brentq(lambda V:n*n*z*(1/(n*V)-1)-(1-V),1e-12,1/n)
# simple rule: gains that change in time, no memory; w is the error about a combination that leaves out the sum
def need(V,n):
    f=lambda x:(V/n+(n-1)*exp(x))*(n*(1-V)/V**2+(n-1)*(1/n-exp(x))/exp(2*x))/n
    r=minimize_scalar(f,bounds=(log(V/n)-3,log(1/n)),method='bounded',options=dict(xatol=1e-12)); return r.fun,exp(r.x)
def simple(z,n):
    g=lambda V:z*n*need(V,n)[0]-(1-V); G=np.exp(np.linspace(log(z),log(.999),300))
    for u,v in zip(G,G[1:]):
        if g(u)>0>=g(v): return brentq(g,u,v)
    return 1.
# best rule with one constant filter for all: (m-1)P^2+mP=xi a^2/(a^2+w^2), w=a sinh r
r=np.linspace(-60,60,60001); dr=r[1]-r[0]; ch=np.cosh(r)
def const(xi,m):
    t=xi/ch**2; P=2*t/(m+np.sqrt(m*m+4*(m-1)*t)); V=-np.expm1(-(np.log1p(1/P)/ch).sum()*dr/pi)
    return V,(1-V)/(((np.log1p(P)+(m-1)*P)*ch).sum()*dr/(4*pi))
def constant(z,m): return const(exp(brentq(lambda u:log(const(exp(u),m)[1]/z),-3,45)),m)[0]
# simple rule with one filter, found by a longer search; here only its error and its bill are computed again, from the equation of the errors
from scipy.linalg import solve_continuous_are as care
FOUND={(2,0.2):(0.00015771447, [0.2763022, -0.3021827, 0.5456402, 0.0750151]),
 (2,1):(0.0039399637, [0.2721341, -0.3031251, 0.5431549, 0.07453596]),
 (10,0.2):(0.0019855704, [-0.00283565, -0.7389846, 0.2133424, -0.05779677]),
 (10,0.5):(0.012147851, [-0.03411688, -0.7429554, 0.2025677, -0.05708992]),
 (10,1):(0.044916578, [-0.1527969, -0.7574772, 0.1619481, -0.05277593])}      # (parts, lead): error, parameters
def filtered(n,V,p):
    q=exp(p[0]); M=np.array([[-V/2,0],[q,-q]]); d=np.array([1,p[1]]); cD=np.array(p[2:])
    ric=lambda c:care(M.T,c[:,None],np.diag([1/n,0.])+1e-15*np.eye(2),np.eye(1))
    cS=exp(brentq(lambda s:n*ric(sqrt(n)*exp(s)*d)[0,0]-1,-3,4,xtol=1e-12))*d
    S=ric(sqrt(n)*cS)+(n-1)*ric(sqrt(n)*cD); return (1-V)*V/(n*(cS@S@cS+(n-1)*cD@S@cD))      # the 2k that it pays
if __name__=="__main__":
    print('n: c_n, C_n, C_n/n, A_n, B_n, n B_n'); [print(' ',n,*(round(x,4) for x in(cn(n),C(n),C(n)/n,A(n),B(n),n*B(n)))) for n in(2,3,5,10,20,100,1000)]
    print('typical errors, 30 without trade: law, constant filter, simple, simple with one filter (its lead), floor')
    for n,l in((2,1),(2,.2),(10,1),(10,.5),(10,.2)):
        z=(l/30)**2; f=''
        if (n,l) in FOUND: V,p=FOUND[n,l]; f='%.3f (lead %.4f, V/2k %.3f)'%(pc(V),pc(filtered(n,V,p)),V/filtered(n,V,p))
        print('  parts',n,'lead',l,':',*('%.3f'%pc(x) for x in(law(z,n),constant(z,n),simple(z,n))),f,'%.3f'%pc(floor(z,n)))
    print('lead below which the simple rule beats the law:',[(n,round(brentq(lambda l:law((l/30)**2,n)-simple((l/30)**2,n),.03,min(10,24/sqrt(n)),xtol=1e-3),2)) for n in(2,3,5,10,30)])
    z=1/900; V=simple(z,2); w=need(V,2)[1]; g1=sqrt((1-V)/2)/(V/2); g2=sqrt(.5-w)/w
    print('two parts, lead 1: loud over quiet gain %.2f, error about one part %.2f, correlation of the two errors %.2f, typical order loud over quiet the same'%((g1+g2)/(g1-g2),pc((V/2+w)/2),(V/2-w)/(V/2+w)))
    print('  a newcomer takes in %.2f times her rent bill; small rent, lower bound %.3f; ten parts %.3f'%((V/2)**2/((V/2+w)/2)/z,1+1/cn(2)**2,1+9/cn(10)**2))
    print('constant filter, V over its limit formula, lead 1 .1 .01 .001:',[[round(constant((l/30)**2,m)/((l/30)**2*(m-1)*log(900/l**2)**2/pi**2),2) for l in(1,.1,.01,.001)] for m in(2,10)])
    from math import gamma as G                 # noisy records of the whole: V^3 = C 2k Sigma s^2, constant filter against best replies
    be=lambda x,y:G(x)*G(y)/G(x+y); Ca=(be(.25,.25)/(sqrt(2)*pi))**3*be(.25,1.5)/(2*pi); Ce=1.5*sqrt(3)
    print('noisy records: C announced %.4f, best replies %.4f, error smaller by %.2f per cent'%(Ca,Ce,100*(1-(Ca/Ce)**(1/3))))
