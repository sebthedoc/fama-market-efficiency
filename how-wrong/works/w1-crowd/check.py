# Every number that work 1 computes itself, and tests by simulation of the statements that are new or were moved here.
import numpy as np, math
from scipy.stats import norm, t as st
from scipy.optimize import brentq
rng=np.random.default_rng(20261225)
P=lambda *a:print(*a)
P('coverage example',.2*80+.3*110+.5*120,(.3*110+.5*120)/.8)
for N in (1,100,10**4,10**6,10**9): P('crowd rho=.01 sigma=50 N',N,50*math.sqrt(.99/N+.01))
psi=lambda k:norm.pdf(k)-k*norm.sf(k)
P('psi ratios',[psi(k)/psi(0) for k in (.5,1,2)],[psi(1)/psi(2),psi(0)/0.5 if 0 else None])
# halving K from 2s; doubling s at K=2s: s*psi
P('from K=2s: K halved x',psi(1)/psi(2),' s doubled x',2*psi(1)/psi(2),' both x',2*psi(.5)/psi(2))
g=lambda s,K:2*s*psi(K/s)
sst=brentq(lambda s:g(s,.01)-.005,1e-4,10); 
for r in (0,2.33e-4,8.0e-4,2.25e-3): P('n* rho',r,(1-r)/(sst**2-r) if sst**2>r else 'none','floor',g(math.sqrt(r),.01) if r else 0)
for r in (2.33e-4,8.0e-4,2.25e-3,.1):
    s=math.sqrt(r); K=brentq(lambda K:g(s,K)-.004,0,10); P('K* rho',r,K,'bound',s*math.sqrt(2*math.log(math.sqrt(2*r/math.pi)/.004)))
# composition example: A=100, 60 follow, 20 against, 20 right, f=+-20%, K=3, lambda=1 (% per unit), own mistakes 30%
for N in (100,10**4,10**6):
    c=np.full(N,100/N); b=np.r_[np.ones(int(.6*N)),-np.ones(int(.2*N)),np.zeros(N-int(.6*N)-int(.2*N))]
    R=2000 if N<=10**4 else 200
    d=[]
    for _ in range(R):
        f=.2*rng.choice([-1,1]); u=.3*rng.standard_normal(N); d.append(max(abs((c*(b*f+u)).sum())-3,0))
    P('composition N',N,np.mean(d),'bounds 5',5+30/math.sqrt(N))
# correctors with risk
P('entry: chi g=.02, omega .3 ->',math.sqrt(2*.02*.09),' cara',.3*math.sqrt(math.exp(.04)-1),' omega .2',math.sqrt(2*.02*.04))
P('learning floor',math.sqrt(900*400/1300))
# prop 7(d): cubic against direct fixed point, and error of the price
def eq(s0,B,Du,A,R,RB,sz):
    VX=s0+B+Du; c3=A*A*Du*(s0+B);c2=2*A*R*Du*s0;c1=R*R*s0*(B+Du)+R*A*s0*B+sz*VX
    h=brentq(lambda a:c3*a**3+c2*a*a+c1*a-s0*sz,0,1e6); r=A*h; al=r+R
    VZ=al*al*s0+r*r*B+sz; C=np.array([[VX,al*s0+r*B],[al*s0+r*B,VZ]]); co=np.linalg.solve(C,[s0,al*s0])
    D=(A+RB+R)/(1+A*co[1]+RB*al*s0/VZ)
    return h,co[0],(al/D-1)**2*s0+(r/D)**2*B+sz/D**2
for sz in (1,.1,1e-3,1e-6):
    P('ree sz2',sz,'R=0',eq(1,.25+.0,.5,1,0,.3,sz),'R=1',eq(1,.25,.5,1,1,.3,sz)[2],' floor',.25/1.25)
# followers
def path(push,b0,gam,bmax,kap,n=400):
    G=[0,push]
    for _ in range(n):
        b=min(b0+gam*max(G[-1],0),bmax); G.append(G[-1]+b*(G[-1]-G[-2])-kap*G[-1])
    return np.array(G)
P('push 10: b .5,.9,1.05 max',[path(10,b,0,9,.03,60).max() for b in (.5,.9,1.05)],'min .9',path(10,.9,0,9,.03).min())
P('push 8, 14',path(8,.5,.02,1.2,.03).max(),path(14,.5,.02,1.2,.03).max(),int(path(14,.5,.02,1.2,.03).argmax()))
P('no pull: 14 monotone',(np.diff(path(14,.5,.02,1.2,0,60))>0).all(),' limit 1.4 with pull, max in 60 months',path(14,.5,.02,1.4,.03,60).max())
# threshold without pull, continuous time: x*=(1-b0)^2/(2 gam); discrete neighbour
P('threshold cont',.5**2/(2*.02)); 
def fin(x): 
    G=[0.,x]
    for _ in range(3000):
        b=.5+.02*G[-1]; G.append(G[-1]+b*(G[-1]-G[-2]))
        if G[-1]>1e4: return np.inf
    return G[-1]
lo,hi=1,20
for _ in range(50):
    m=(lo+hi)/2
    if fin(m)==np.inf: hi=m
    else: lo=m
P('threshold discrete',lo,' finals cont x=4,6',[(.5-math.sqrt(.25-.04*x))/.02 for x in (4,6)],'disc',fin(4))
# likeness
rho=lambda ph,z,o=1:ph**2*z**2/(o*o+ph*z*z)
P('likeness',rho(.1,.15),.1*.15,1/.015,rho(.5,2),rho(.5,2,3))
Z=2*rng.standard_normal(400000);J=rng.random((2,400000))<.5; e=rng.standard_normal((2,400000))+J*Z
P('sim likeness',np.corrcoef(e)[0,1])
# resale
for n in (2,3,10,100,1000):
    from scipy.integrate import quad
    P('E max of',n,quad(lambda x:x*n*norm.pdf(x)*norm.cdf(x)**(n-1),-10,10)[0])
# few shares
P('few',[(q,norm.ppf(1-q),30*norm.ppf(1-q)) for q in (.5,.2,.05,.005)])
for N in (1000,10**4,10**5,10**6): P('50 shares among',N,np.mean([-np.partition(-rng.standard_normal(N),49)[49] for _ in range(20)]),norm.ppf(1-50/N))
# proof
th=math.log(2)/3; P('proof',th,.3*th,.3*th/.2,(2/(.3*th/.2))**2,'info',th*.09/(2*.04),'power',norm.cdf(math.sqrt(th*.09/(2*.04))-1.645),'size needed for z=2',math.sqrt(4*2*.04/th))
P('episodes for z=2',4/(th*.09/(2*.04)),' constant gain linear closing within',(.3/.4)**2)
# tail
nu=3; sc=.10/math.sqrt(nu/(nu-2)); P('tail P(|g|>.5): normal',2*norm.sf(5),'t3',2*st.sf(.5/sc,3),'t5',2*st.sf(.5/(.10/math.sqrt(5/3)),5))
P('likely once in, observations',1/(2*st.sf(.5/sc,3)))
# selection with entry
# A 1% rate etc
# Prop on many securities
def F(q,Eg2,s2,w0,wm,g,chi,A=1):
    L=w0+q*wm
    G=lambda y:(1/(2*g))*(q*(A*L/(A*L+y))**2*Eg2/L+(A*w0/(A*w0+y))**2*(q-1)*s2/w0)
    y=0 if G(0)<=chi else brentq(lambda y:G(y)-chi,0,1e9)
    return (A*L/(A*L+y))**2*Eg2,(A*w0/(A*w0+y))**2*(q-1)*s2/q
for q in (1,10,100,1000,100000): P('many q',q,F(q,.04,.04,.09,.04,1,.02),'limit',min(.04,2*.02*.04))
P('q=2 s2=9',F(2,1,9,1,1,1,.5))
