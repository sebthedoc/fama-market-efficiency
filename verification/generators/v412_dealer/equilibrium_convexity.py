"""Two-state game, units m=a=sigma=1. Solves the free-boundary problem of Lemma dq:lem:red by shooting
(own code) and tests whether the equilibrium surplus is convex in the charge. Floating point."""
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import fsolve
from scipy.special import dawsn
E0=0.9241388730
def end(G,d,k,mode,T=None):
    def f(t,z):
        q,v,D,y=z; b=2/q-k; P=G-D/2
        return [v,2/b**2*(P*v+q*(1-q/2)),y,2/b**2*(P*y+D)]
    s=solve_ivp(f,(0,T),[1,0,-d,1],rtol=1e-11,atol=1e-12)
    return s.y[:,-1]
def solve(k,g0):
    c=1-k
    def half(u):
        G,d,T=u; q,v,D,y=end(G,d,k,0,T); return [q-2,D,(2/q-k)*y-2*c]
    def two(u):
        G,d,T=u; q,v,D,y=end(G,d,k,0,T); b=2/q-k; g=b*v/q**2; s=2/q-1; e=-D/(2*c)
        return [b*y-2*c, g+s*e-G, s-2*G*dawsn(e)]
    f=half if k>=0.8136 else two
    u,_,ok,_=fsolve(f,g0,full_output=1,xtol=1e-12)
    q=end(*u[:2],k,0,u[2])[0]
    return u,1/q,ok==1,np.abs(f(u)).max()
res={}
import warnings; warnings.filterwarnings('ignore')
def scan(k,G):
    """least residual over (delta,T) at a given surplus, one integration for each delta"""
    c=1-k; best=(9,None)
    for d in np.linspace(.05,3,60):
        def f(t,z):
            q,v,D,y=z; b=2/q-k; P=G-D/2
            return [v,2/b**2*(P*v+q*(1-q/2)),y,2/b**2*(P*y+D)]
        ev=lambda t,z:z[0]-2.02
        ev.terminal=True
        ev2=lambda t,z:z[3]
        ev2.terminal=True
        r=solve_ivp(f,(0,4),[1,0,-d,1],rtol=1e-8,atol=1e-9,events=(ev,ev2),max_step=.02)
        q,v,D,y=r.y; b=2/q-k; g=b*v/q**2; s=2/q-1; e=-D/(2*c)
        if k>=.8136: R=abs(q-2)+abs(D)+abs(b*y-2*c)
        else: R=abs(b*y-2*c)+abs(g+s*e-G)+abs(s-2*G*dawsn(e))+9*(r.t<.05)
        i=R.argmin()
        if R[i]<best[0]: best=(R[i],[G,d,r.t[i]])
    return best[1]
def go(ks,u):
    for k in ks:
        u2,p,ok,e=solve(k,u)
        if e>1e-7: print('fail',k,e); return
        res[round(float(k),5)]=(u2[0],p); u=u2
go(np.round(np.arange(.5,.8101,.01),3),scan(.5,.5295))
go(np.round(np.arange(.5,.0499,-.01),3),scan(.5,.5295))
go(np.round(np.arange(.9,.9901,.01),3),scan(.9,.185))
go(np.round(np.arange(.9,.8199,-.01),3),scan(.9,.185))
ks=np.array(sorted(res)); G=np.array([res[k][0] for k in ks])
for k in (.1,.2,.5,.7,.9,.99):
    if k in res: print('charge %.2f  surplus %.5f  p* %.5f  hidden %.5f'%(k,*res[k],E0*(1-k)))
assert np.allclose(np.diff(ks),.01)
d2=np.diff(G,2)/1e-4
print('grid',ks[0],ks[-1],len(ks)); print('second differences: positive up to charge',ks[1:-1][d2>0].max() if (d2>0).any() else None,' min',d2.min())
print('sign pattern',[(float(k),round(float(x),3)) for k,x in zip(ks[1:-1],d2)][::6])
g=lambda k:res[k][0]
print('chord at 0.7 between 0.5 and 0.9: %.5f, equilibrium %.5f'%((g(.5)+g(.9))/2,g(.7)))
print('least convex-consistent bound at 0.5 from (0,eta0),(0.9): %.5f, equilibrium %.5f'%(E0*4/9+g(.9)*5/9,g(.5)))
