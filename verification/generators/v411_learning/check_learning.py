"""Checks for Section N17. (1) product law and separate traders from Lyapunov equations of the closed system. (2) bunching: direct variance recursion
against the formula, its minimum. (3) jump-free Monte Carlo of the separate-data rule. (4) one-asset bunched rule by Monte Carlo."""
import numpy as np
from scipy.linalg import solve_continuous_lyapunov as lyap
from scipy.optimize import minimize_scalar
rng=np.random.default_rng(1); worst=0
def system(a,S,sg,R,N,b):
    Ri=R/N; s=S/(a+np.sqrt(a*a+R*S)); K=a+R*s; rK=R*s/2
    # gain: G from sigma^-2 b^2 G^2+2aG = S-2as
    q=(b/sg)**2; G=(-a+np.sqrt(a*a+q*(S-2*a*s)))/q; lam=b*G/sg**2; d=N+2
    A=np.zeros((d,d)); A[0,0]=-a; B=np.zeros((d,N+2)); B[0,0]=np.sqrt(S)
    for i in range(N): A[1+i,0]=s*Ri; A[1+i,1+i]=-K; B[1+i,1+i]=s*np.sqrt(Ri)
    A[-1,1:-1]=lam*b; A[-1,-1]=-a-lam*b; B[-1,-1]=lam*sg
    return A,B,s,G,rK,lam,K
for _ in range(300):
    a,S,sg,R,b=np.exp(rng.uniform(-1.5,1.5,5)); N=int(rng.integers(1,6)); A,B,s,G,rK,lam,K=system(a,S,sg,R,N,b); C=lyap(A,-B@B.T)
    u=np.zeros(N+2); u[0]=1; u[-1]=-1; V=u@C@u; t=np.ones(N+2)*b; t[0]=0; t[-1]=-b; X=t@C@t; rT=X/2/sg**2; V0=S/2/a
    w=np.zeros(N+2); w[1]=b; w[-1]=-b/N; Xi=w@C@w
    e1=abs((1-V/V0)/(rK/(a+rK)*rT/(a+rT))-1); e2=abs(N*N*Xi/(b*b*(G+(N-1)*(S-2*a*s)/2/K))-1); worst=max(worst,e1,e2)
print("1. product law and cost of separation, 300 random markets, N=1..5: largest relative error %.1e"%worst)
f=lambda x:x*(2/np.expm1(x)+.5); m=minimize_scalar(f,bounds=(.1,5),method='bounded'); print("2. least factor at equal rates %.4f at 2 r delta = %.3f (steady 2, bound 1)"%(m.fun,m.x))
for rK,rT,dl in ((1,1,.8),(.5,2,.7),(3,1,.3)):
    S=1.; n=20000; p=1/np.expm1(2*rK*dl)*dl; pn=dl/(np.expm1(2*rK*dl)); nv=1/(1/p-1/(p+dl)); P=4000; mu=np.zeros(P); h=np.zeros(P); pp=np.zeros(P); vh=0.; g=0.; E=0.;eff=0.;c=0
    for k in range(400):
        inc=rng.normal(size=(P,2))*np.sqrt(dl/2); mid=mu+inc[:,0]; mu2=mu+inc.sum(1); err=((mu-pp)**2+4*(mid-pp)**2+(mu2-pp)**2)/6 # Simpson in the mean (linear growth)
        if k>100: E+=err.mean(); c+=1
        mu=mu2; vh+=dl; z=mu+rng.normal(size=P)*np.sqrt(nv); kg=vh/(vh+nv); hn=h+kg*(z-h); g+=vh*kg; vh*=1-kg; h=hn
        # burst: public sees h through noise with total information rT*dl
        g2=g*np.exp(-2*rT*dl); nn=1/(1/g2-1/g); kk=g/(g+nn); pp=pp+kk*(h+rng.normal(size=P)*np.sqrt(nn)-pp); g=g2
    print("   bunched rK=%g rT=%g delta=%g: simulated V %.4f formula %.4f steady %.4f lower bound %.4f"%(rK,rT,dl,E/c,dl*(1/np.expm1(2*rK*dl)+1/np.expm1(2*rT*dl)+.5),.5/rK+.5/rT,.5/min(rK,rT)))
a,S,sg,R,N,b=.5,1.,1.,4.,3,2.; A,B,s,G,rK,lam,K=system(a,S,sg,R,N,b); P=4000; dt=.002; Z=np.zeros((P,N+2)); acc=0;c=0
for k in range(int(12/dt)):
    Z=Z+Z@A.T*dt+rng.normal(size=(P,N+2))*np.sqrt(dt)@B.T
    if k*dt>5 and k%25==0: acc+=((Z[:,0]-Z[:,-1])**2).mean(); c+=1
print("3. three separate traders, Monte Carlo V %.4f, theory s+G %.4f"%(acc/c,s+G))
print("4. limit of the coded construction: D/v(r) for a=.5, r=1.3")
a,S,r=.5,1.,1.3
for dl,eta in ((.1,1e-3),(.01,1e-5),(.001,1e-7)):
    al=np.exp(-a*dl); q=S/2/a*(1-al**2); z=np.exp(-2*r*dl); print("   delta=%g eta=%g: %.5f"%(dl,eta,(q+eta)*z/(1-al**2*z)/(S/2/(a+r))))
bad=0; gap=np.inf
for _ in range(100000):
    a,S,sg,T,chi=np.exp(rng.uniform(-2,2,5)); V=rng.uniform(0,1)*S/2/a; s=rng.uniform(0,1)*V; c=sg*np.sqrt(S-2*a*V)
    d=(c-(chi+sg**2/T)*(S-2*a*V)/2/V)-(c-c*c/2/T/(V-s)-chi*(S-2*a*s)/2/s); bad+=d<0; gap=min(gap,d/c)
print("5. cost corollary: exact frontier (ii) above bound (i) in %d of 100000 random cases (should be 0), least gap/c %.1e"%(bad,gap))
