"""Two states +-1, a=sigma=1, charge kappa|x|: hidden orders, equilibrium, commitment.  Floating point.
Equilibrium: equations of Lemma dq:lem:red of the book (both types trade on (1-p*,p*), one type outside).
Commitment: score of cm:thm:dual (centred=False).  Also W and eta = W'(V) with commitment.
usage: check_value.py"""
import numpy as np
from scipy.integrate import solve_ivp, cumulative_trapezoid as ct, trapezoid as tz, quad
from scipy.optimize import root, brentq
from scipy.special import dawsn
e0=brentq(lambda e:1-2*e*dawsn(e),.5,1.5); eta0=1/(2*dawsn(e0))
# --- commitment problem in y=2p-1:  D=G-w y^2-y v(+y artanh y/T), v'=beta^2/(2D), c=2D/beta
def commit(kap,w=0.,T=None):
    b=(lambda y:1-kap/(1+y)); at=(lambda y:y*np.arctanh(y)/T) if T else (lambda y:0.*y)
    end=1-1e-9
    def run(G):
        f=lambda y,z:[b(y)**2/(2*max(G-w*y*y-y*z[0]+at(y),1e-13))]
        ev=lambda y,z:G-w*y*y-y*z[0]+at(y)-1e-7; ev.terminal=True
        try: s=solve_ivp(f,(0,end),[0.],events=ev,rtol=1e-10,atol=1e-12,method='LSODA',dense_output=True)
        except ValueError: return None,False
        return s,s.status==0 and s.t[-1]>=end*(1-1e-13)
    lo,hi=0.,w+3.
    for _ in range(55):
        m=.5*(lo+hi)
        if run(m)[1]: hi=m
        else: lo=m
    s,_=run(hi); x=np.linspace(0,1,60001)[1:-1]; y=1-(1-x)**2; y=y[y<s.t[-1]]; v=s.sol(y)[0]; D=hi-w*y*y-y*v+at(y); c=2*np.maximum(D,1e-9)/b(y)
    y=np.r_[0,y]; c=np.r_[2*hi/b(0.),c]; J=np.exp(-ct(2*y/c**2,y,initial=0)); lam=2*J/c**2; N=tz(lam,y)
    A=lambda h:tz(lam*h,y)/N; V=1-A(y*y); q=np.where(y<1,1-y*y,1)
    sur=A(b(y)*c) if T is None else A(c-c*c/(2*T*q))
    return hi,V,sur
# --- equilibrium
def path(G,d,k):
    def f(t,y):
        q,qd,D,Dd=y;b=2/q-k;P=G-D/2
        return [qd,2*(P*qd+q*(1-q/2))/b**2,Dd,2*(P*Dd+D)/b**2]
    ev=lambda t,y:(2/y[0]-k)*f(t,y)[3]-2*y[1]*y[3]/y[0]**2; ev.terminal=True; ev.direction=1
    half=lambda t,y:y[0]-2; half.terminal=True
    return solve_ivp(f,(0,8),[1,0,-d,1],events=[ev,half],dense_output=True,rtol=1e-10,atol=1e-12,max_step=.02)
def res(z,k):
    s=path(*z,k)
    if not len(s.t_events[0]): return [9,9]
    q,qd,D,Dd=s.y_events[0][0]; return [2/q-1-2*z[0]*dawsn(-D/(2*(1-k))),(2/q-k)*Dd-2*(1-k)]
def res2(z,k):      # p*=1/2: the path reaches p=1/2 with Delta=0 and g(1/2)=Gamma-type smoothness of W: W_-'=(1-k)/g is automatic
    s=path(*z,k)
    if not len(s.t_events[1]): return [9,9]
    q,qd,D,Dd=s.y_events[1][0]; return [D,(2/q-k)*Dd-2*(1-k)]
def equil(k,z0):
    for d in (0,.1,-.1,.2,-.2,.35):
        r=root(res,[z0[0],z0[1]+d],args=(k,),tol=1e-11)
        if r.success and max(map(abs,r.fun))<1e-7 and r.x[0]>(1-k)*eta0-1e-6: kind=1; break
    else:
        for d in (0,.1,-.1,.2,-.2,.35):
            r=root(res2,[z0[0],z0[1]+d],args=(k,),tol=1e-11)
            if r.success and max(map(abs,r.fun))<1e-7: kind=2; break
        else: return None
    G,d=r.x; s=path(G,d,k); te=s.t[-1]; t=np.unique(np.r_[np.geomspace(1e-7,te,8000),np.linspace(1e-3*te,te,8000)]); y=s.sol(t)
    q,qd=y[0],y[1]; p=1/q; g=(2/q-k)*qd/q**2; e1=max(-y[2][-1]/(2*(1-k)),0) if kind==1 else 0.
    e=np.linspace(0,e1,4001); S=2*G*dawsn(e); gc=G*(1-2*e*dawsn(e)); pc=(1+S)/2
    if kind==1: Lc=ct(-S/gc,e,initial=0); m1=np.exp(Lc)/gc; L1=Lc[-1]
    else: m1=0*e; L1=0.
    r_=qd/q**2; I=ct((2*p-1)/g**2*r_*t,np.log(t),initial=0); m2=np.exp(L1+I-I[-1])*r_/g**2
    A=lambda a,b:(tz(m1*a,e)+tz(m2*b,t))/(tz(m1,e)+tz(m2,t))
    V=A(4*pc*(1-pc),4*p*(1-p)); sur=A(2*gc,2*g)-k*A(2*gc,g/p); low=k*A(2*gc-gc/pc,0*g)
    return G,d,p[-1],V,sur,low
if __name__=='__main__':
    print(f"hidden orders: F=(1-kappa)*{eta0:.5f}, error {commit(0.)[1]:.5f}")
    print("kappa  F        Gamma    G_com    (Gamma-F)/(F0-F) (G_com-F)/(F0-F)  p*     V_eq    V_com   check: payoff_eq payoff_com, G_com-Gamma, its lower bound")
    z=(.92,2.); 
    for k in (.01,.02,.05,.1,.2,.31623,.4,.5,.6,.7,.8,.9,.95,.99):
        F=(1-k)*eta0; C,Vc,Sc=commit(k); r=equil(k,z)
        if r is None: print(k,f"{F:.5f} no equilibrium found  {C:.5f}",flush=True); continue
        z=r[:2]; print(f"{k:<7}{F:.5f}  {r[0]:.5f}  {C:.5f}  {(r[0]-F)/(eta0-F):.4f}  {(C-F)/(eta0-F):.4f}  {r[2]:.4f}  {r[3]:.4f}  {Vc:.4f}   {r[4]:.5f} {Sc:.5f}  {C-r[0]:.5f} {r[5]:.5f}",flush=True)
    for nm,k,T in (("kappa=0",0.,None),("kappa=0.5",.5,None),("quadratic, T=1",0.,1.)):
        print(f"price of accuracy with commitment, {nm}: eta, V, W, check W'(V) by differences")
        for w in (0,.25,.5,1.,2.,4.,8.):
            G,V,S=commit(k,w,T); 
            h=.02*(1+w); a=commit(k,w+h,T); b=commit(k,w-h,T) if w>0 else (G,V,S)
            print(f"   {w:<5} {V:.4f} {S:.5f}   {(a[2]-b[2])/(a[1]-b[1]):.3f}",flush=True)
