"""Own numerical checks for r111 (appendix A of the package against the first paper). Seeds fixed."""
import numpy as np
from scipy.stats import norm
from scipy.linalg import toeplitz, eigvalsh
from scipy.integrate import quad
from scipy.optimize import linprog, brentq
rng=np.random.default_rng(111)

print("T1: hull distance never exceeds the price error; random clouds in the plane")
worst=1
from scipy.optimize import minimize
for _ in range(300):
    n=rng.integers(2,7); X=rng.normal(size=(n,2))+rng.normal(size=2); w=rng.dirichlet(np.ones(n))
    # distance of 0 to the hull by nonnegative least squares with a heavy row for sum=1
    from scipy.optimize import nnls
    M=1e5; a,_=nnls(np.vstack([X.T,M*np.ones(n)]),np.r_[0,0,M]); a/=a.sum()
    worst=min(worst,np.linalg.norm(w@X)-np.linalg.norm(a@X))
print("  smallest (price error - hull distance) =",round(worst,6))
print("  (vi) N=3: price of 4 at 0 and 4 at 2 =",np.mean([0]*4+[2]*4),"; open set S=(1,2), value 1: closure touches 1, every price > 1")

print("T3: exact G by quadrature against both bounds; t4 factor, sign-type and normal private parts, unequal weights")
from scipy.stats import t as tt
bad=0;tab=[]
for k in range(8):
    N=[2,3,5,10,30,100,300,1000][k]; w=rng.pareto(1.5,N)+.1; w/=w.sum(); A=1.7; lam=.6; K=.3*k/4; sig=.8
    beta=rng.normal(.4,.7,N); c=A*w; B=c@beta; H=w@w
    s=np.sqrt((c**2).sum())*sig                 # private parts normal, so D|f ~ N(Bf,s^2)
    def h(m): # E lam(|m+sZ|-K)^+
        g=lambda a: s*(norm.pdf(a)-a*norm.sf(a))
        return lam*(g((K-m)/s)+g((K+m)/s))
    G=quad(lambda f:h(B*f)*tt.pdf(f,4),-np.inf,np.inf,limit=400)[0]
    L=2*lam*quad(lambda f:(abs(B)*f-K)*tt.pdf(f,4),K/abs(B),np.inf)[0]
    U=L+lam*A*sig*np.sqrt(H); tab.append((N,B,L,G,U)); bad+=not(L-1e-9<=G<=U+1e-9)
for r in tab: print("  N=%4d B=%6.3f  L=%.4f G=%.4f U=%.4f"%r)
print("  violations:",bad)
print("  adding correct money (beta=0,u=0) to a population, A3 as written: D = sum c_i eps_i is unchanged, so G is unchanged.")
c=np.array([1.]);
for extra in (0,1,4): print("    correct money",extra,": A =",1+extra,", B = 1.0, E|D| =",round(np.sqrt(2/np.pi),4),"; price as weighted mean (Prop A.1): error =",round(np.sqrt(2/np.pi)/(1+extra),4))

print("P2: closed form")
psi=lambda k:norm.pdf(k)-k*norm.sf(k)
print("  psi(k)/psi(0), k=.5,1,2:",[round(psi(k)/psi(0),4) for k in(.5,1,2)])
for s,K in((1,.5),(2,3),(.3,.1)):
    q=2*quad(lambda x:(x-K)*norm.pdf(x,0,s),K,np.inf)[0]; print("  s,K",s,K,"quad",round(q,8),"formula",round(2*s*psi(K/s),8))
m,sd,K=1.,1.,.5
g=lambda a:norm.pdf(a)-a*norm.sf(a)
print("  f normal with mean 1, sd 1, B=1, K=.5: true L =",round(g(K-m)+g(K+m),4)," formula with Var f =",round(2*psi(K),4))
q=1e-4
def Gr(r):
    s=np.sqrt((1-r)/2); mu=np.sqrt(r)*q**-.5
    fold=lambda m: s*np.sqrt(2/np.pi)*np.exp(-m*m/2/s/s)+m*(1-2*norm.cdf(-m/s))
    return (1-q)*fold(0)+q*fold(mu)
print("  rare shock: G(0),G(.5) =",round(Gr(0),4),round(Gr(.5),4),"; mean square 0.5 -> 0.75")

print("T5: exact KL, bound, exact power of the likelihood-ratio test (numerical inversion), T=600, v=16")
T=600;v=16.
def cf_cdf(a,x):  # P(sum a_j Z_j^2 <= x), Gil-Pelaez / Imhof
    f=lambda u: np.sin(.5*np.sum(np.arctan(np.outer(u,a)),1)-.5*x*u)/(u*np.exp(.25*np.sum(np.log1p(np.outer(u,a)**2),1)))
    sc=1/np.sqrt((a**2).sum()); xs,ws=np.polynomial.legendre.leggauss(40)
    tot=0; edges=np.linspace(0,60*sc,121)
    for lo,hi in zip(edges[:-1],edges[1:]): 
        u=(hi-lo)/2*xs+(hi+lo)/2; tot+=(hi-lo)/2*(ws@f(u))
    return .5-tot/np.pi
for th in(.97,.99,.995,.998):
    sr=1+2*(1-th)*v; h=np.arange(1,T); r=np.r_[1,-v*(1-th)**2*th**(h-1.)/sr]
    e=eigvalsh(toeplitz(r)); KL=-.5*np.log(e).sum(); b=T*(v/sr)**2*(1-th)**3/(1+th)
    # reject when Q = sum y_j^2 (1-1/e_j) is large; y~N(0,1) under P0, var e_j under P
    a0=1-1/e; a1=e-1
    sd=np.sqrt(2*(a0**2).sum()); c=brentq(lambda x:cf_cdf(a0,x)-.95,a0.sum()-6*sd,a0.sum()+8*sd)
    print("  theta=%.3f half-life %.0f cond %s maxabs(e-1)=%.3f KL=%.4f bound=%.4f power=%.4f pinsker=%.3f"%(th,np.log(.5)/np.log(th),2*(1-th)*v<=1,abs(e-1).max(),KL,b,1-cf_cdf(a1,c),.05+np.sqrt(KL/2)))
print("  same gap, theta=.99, longer records: power")
for T2 in(1200,3000,6000):
    th=.99; sr=1+2*(1-th)*v; h=np.arange(1,T2); e=eigvalsh(toeplitz(np.r_[1,-v*(1-th)**2*th**(h-1.)/sr])); a0=1-1/e;a1=e-1
    sd=np.sqrt(2*(a0**2).sum()); c=brentq(lambda x:cf_cdf(a0,x)-.95,a0.sum()-6*sd,a0.sum()+8*sd); print("   months",T2,round(1-cf_cdf(a1,c),3))
# autoregression: simulated autocovariances
th,N,rho=.9,5,.3; R=400000; eps=rng.normal(size=(N,)); 
eta=rng.normal(size=R); z=rng.normal(size=R)/np.sqrt(N)
from scipy.signal import lfilter
x=lfilter([np.sqrt(1-th**2)],[1,-th],np.sqrt(rho)*eta+np.sqrt(1-rho)*z)[1000:]; vv=(1-rho)/N+rho; d=np.diff(x)
print("  mean AR: var sim %.4f formula %.4f; gamma_1,2 sim %.5f %.5f formula %.5f %.5f"%(x.var(),vv,(d[1:]*d[:-1]).mean(),(d[2:]*d[:-2]).mean(),-vv*(1-th)**2,-vv*(1-th)**2*th))
y=np.linspace(-.5,.5,100001); print("  max of x-ln(1+x)-x^2 on [-.5,.5]:",(y-np.log1p(y)-y*y).max())
