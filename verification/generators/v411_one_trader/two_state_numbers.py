# (1) solve the free-boundary problem of the book anew (units m=a=sigma=1), (2) direct payoff from the stationary law,
# (3) first-order charge of the one-sided profile. Floating point.
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import fsolve
from scipy.special import dawsn
e0=0.9241388730; Dp=lambda x:1-2*x*dawsn(x)
def shoot(G,dl,k):
    c=1-k
    def f(t,y):
        q,qd,D,Dd=y;b=2/q-k;P=G-D/2
        return[qd,2*(P*qd+q*(1-q/2))/b**2,Dd,2*(P*Dd+D)/b**2]
    ev=lambda t,y:P1(y,k)-2*c
    def P1(y,k):return (2/y[0]-k)*y[3]
    # touch = minimum of F: find min of F-2c along trajectory up to q=2
    out=lambda t,y:y[0]-2; out.terminal=True
    s=solve_ivp(f,[0,5],[1,0,-dl,1],events=out,rtol=1e-10,atol=1e-12,dense_output=True)
    t=np.linspace(0,s.t[-1],20001);y=s.sol(t);F=(2/y[0]-k)*y[3];i=np.argmin(F)
    if 0<i<len(t)-1:
        a=np.polyfit(t[i-1:i+2]-t[i],F[i-1:i+2],2);t1=t[i]-a[1]/2/a[0];Fm=np.polyval(a,t1-t[i])
    else:t1,Fm=t[i],F[i]
    q,qd,D,Dd=s.sol(t1);return Fm-2*c,2/q-1-2*G*dawsn(-D/2/c),t1,s
def solve(k,x0):
    r,_,ok,_=fsolve(lambda z:shoot(z[0],z[1],k)[:2],x0,full_output=True,xtol=1e-11)
    fm,ps,t1,s=shoot(*r,k);G=r[0];q1=s.sol(t1)[0];p1=1/q1
    tt=np.linspace(1e-6,t1,4001);Y=s.sol(tt);p=1/Y[0];b=2/Y[0]-k;g=b*Y[1]/Y[0]**2
    p2=np.linspace(.5,p1,4001)[:-1];from scipy.interpolate import interp1d
    et=np.linspace(0,min(e0,1),200001);sG=2*G*dawsn(et);g2=G*Dp(np.interp(2*p2-1,sG,et))
    P=np.r_[p2,p[::-1]];GG=np.r_[g2,g[::-1]]
    # stationary density of p: drift (1-2p)/2, diffusion g
    I=np.r_[0,np.cumsum(np.diff(P)*.5*(((1-2*P)/GG**2)[1:]+((1-2*P)/GG**2)[:-1]))]
    w=np.exp(I)/GG**2;tr=lambda f:np.sum(np.diff(P)*.5*(f[1:]+f[:-1]))
    vol=np.where(P<p1,2*GG,GG/P);pay=tr(w*(2*GG-k*vol))/tr(w)
    return r,ok,p1,pay,tr(w*2*GG*(P>p1))/tr(w)
x0=[.6729,1.6]
print('kappa  Gamma  direct payoff  F=(1-k)eta0  p*  Gamma/F  (Gamma-F)/(eta0 k)  bound E[2g;one-sided]')
best={}
for k in(.31623,.2,.1,.05,.02,.01,.4,.5,.7):
    base=best.get(min(best,key=lambda j:abs(j-k))) if best else None
    for dl in([base[1]] if base is not None else [])+list(np.linspace(1.4,2.6,13)):
        try:r,ok,p1,pay,E2=solve(k,[base[0] if base is not None else (1-k)*e0*1.06,dl])
        except Exception:continue
        if ok==1 and p1>.5 and p1<1 and r[1]>2*r[0]-1e-6: break
    else: print(k,'no convergence');continue
    best[k]=r;F=(1-k)*e0
    print(f'{k:.5f} {r[0]:.6f} {pay:.6f} {F:.6f} {p1:.5f} {r[0]/F:.5f} {(r[0]-F)/e0/k:.5f} {E2:.5f}',flush=True)
Z=quad(lambda x:np.exp(x*x),0,e0)[0]
g=lambda x:e0*Dp(x);pm=lambda x:.5+e0*dawsn(x)
A=quad(lambda x:np.exp(x*x)*2*g(x),0,e0)[0]/Z;B=quad(lambda x:np.exp(x*x)*g(x)/pm(x),0,e0)[0]/Z
print('no charge: E 2g',A,' one-sided volume',B,' ratio',B/A)
