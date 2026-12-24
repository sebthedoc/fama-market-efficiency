"""Floating-point checks (support, not proof).
A: news = compound Poisson +-J at rate Sigma/J^2, orders x=beta*e, exact lattice filter (a=0)
   or grid filter (a>0). Prints V, m^2/(V X) (=1), c(V)/m (>1) and the balance <c_t^2>/c(V)^2 (=1).
B: algebra of the master inequality.  C: a randomised non-Gaussian profile in one block."""
import numpy as np, sys
part=sys.argv[1]
rng=np.random.default_rng(1)
def lattice(J,beta=1.,Sig=1.,sig=1.,H=60.,paths=400,dt=None):
    r=Sig/J**2; dt=dt or min(2e-3, .03/J**2, .02/r); n=int(H/dt)
    if n>60000: n=60000
    K=int(np.ceil(4*np.sqrt(n*dt*Sig)/J))+3; g=J*np.arange(-K,K+1)
    pi=np.zeros((paths,g.size)); pi[:,K]=1; idx=np.full(paths,K)
    A=[];B=[]
    for i in range(n):
        j=rng.random(paths); idx=np.clip(idx+(j<r*dt/2)*1-(j>1-r*dt/2)*1,0,2*K)
        q=pi*(1-r*dt); q[:,1:]+=pi[:,:-1]*r*dt/2; q[:,:-1]+=pi[:,1:]*r*dt/2; pi=q
        dY=beta*g[idx]*dt+sig*np.sqrt(dt)*rng.standard_normal(paths)
        l=(beta*g[None]*dY[:,None]-.5*beta**2*g[None]**2*dt)/sig**2
        pi=pi*np.exp(l-l.max(1,keepdims=True)); pi/=pi.sum(1,keepdims=True)
        if i>n/3:
            p=pi@g; v=pi@g**2-p**2; A.append(np.mean((g[idx]-p)**2)); B.append([v.mean(),(v**2).mean()])
    V=np.mean(A); v,v2=np.mean(B,0); return V,v,beta**2*v2/(sig**2*Sig),n*dt
if part[0]=='A':
    J=float(part[1:]); V,v,b,T=lattice(J); print(f"A J={J:4} V(true)={V:.4f} V(filter)={v:.4f} <c_t^2>/c^2={b:.3f} horizon={T:.0f} x 400 paths (Gaussian floor 1)")
if part=='B':
    print("B  master inequality on the Gaussian set, and frontier at s=c/T")
    bad=0;worst=0
    for _ in range(200000):
        a,rho=rng.exponential(1,2)*rng.integers(0,2,2); Sg,sg,T=rng.exponential(1,3)+.05
        top=(Sg/(a+np.sqrt(a*a+rho*Sg))) if a+rho>0 else 10.
        V=top*rng.random(); c=sg*np.sqrt(max(Sg-2*a*V-rho*V*V,0))
        if c<1e-6 or V<1e-6: continue
        s=c/T; m=c*rng.uniform(-1,1); X=max(c*c/V+(m*m-c*c)/s,0)   # weakest X allowed by this s
        lhs=m-X/(2*T); rhs=T*V/2-(c-T*V)**2/(2*T*V)
        bad+= lhs>rhs+1e-9*(1+abs(rhs)); 
    print(" violations of frontier:",bad)
if part=='C':
    print("C  one block: contraction lower bound, two-point-mixture belief")
    def ent(f,d): f=f[f>1e-300]; return -np.sum(f*np.log(f))*d
    z=np.linspace(-30,30,60001); d=z[1]-z[0]; N=lambda x,m,v:np.exp(-(x-m)**2/2/v)/np.sqrt(2*np.pi*v)
    mn=9
    for u in [0,.5,1,3]:
      for t in [.05,.5,2]:
        for s in [.05,.3,1,5,50]:
          for Q in [.001,.1,3]:
            al=.8; V=u*u+t; f=.5*N(z,u,t)+.5*N(z,-u,t); f1=.5*N(z,al*u,al*al*t+Q)+.5*N(z,-al*u,al*al*t+Q)
            s1=al*al*s+Q; V1=al*al*V+Q
            k=-ent(f,d)+.5*np.log(2*np.pi*s)+V/2/s; k1=-ent(f1,d)+.5*np.log(2*np.pi*s1)+V1/2/s1
            mn=min(mn,(k-k1)-al*al*Q*(V-s)**2/(2*s*s1*V1))
    print(" min(contraction - bound) =",mn)
