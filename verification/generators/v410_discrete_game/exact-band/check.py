"""Check of the closed-form equilibrium, Sigma=sigma_z=1 (lambda=1), reset rate r, charge vk. (A) independent finite-difference solution of the trader's problem by policy iteration on a penalised scheme;
(B) simulation of the reset game: payoff per unit time of reflection at other bands and of an order with a public push, against the same price rule."""
import numpy as np, sys
from scipy.optimize import brentq
r,vk=float(sys.argv[1]),float(sys.argv[2]); ka=r**.5; L=brentq(lambda L:L-np.tanh(ka*L)/ka-vk,1e-9,vk+2/ka); Gam=1-vk/L
print("r %g vk %g: L %.5f, V %.5f, surplus %.5f; small-charge value (3 vk/r)^(1/3) %.5f"%(r,vk,L,L*L/3,Gam,(3*vk/r)**(1/3)))
# (A) w'' - r w <= 0, |e-w'|<=vk, one equality; markov chain with free moves
def fd(n,X=None):
    X=3*L; e=np.linspace(-X,X,n); h=e[1]-e[0]; w=np.zeros(n); q=1/h**2; mode=np.zeros(n,int)
    from scipy.linalg import solve_banded
    for it in range(400):
        lo=np.zeros(n);di=np.ones(n);up=np.zeros(n);b=np.zeros(n)
        i=mode==0; lo[i]=-q;up[i]=-q;di[i]=2*q+r
        i=mode==1; lo[i]=-1/h; di[i]=1/h; b[i]=(e-vk)[i]            # buy: e falls, w(e)-w(e-h)=h(e-vk)
        i=mode==-1; up[i]=-1/h; di[i]=1/h; b[i]=(-e-vk)[i]
        ab=np.zeros((3,n)); ab[0,1:]=up[:-1]; ab[1]=di; ab[2,:-1]=lo[1:]; w=solve_banded((1,1),ab,b)
        gen=np.full(n,-1e9); gen[1:-1]=(q*(w[2:]+w[:-2]-2*w[1:-1])-r*w[1:-1]); buy=np.full(n,-1e9); buy[1:]=(e[1:]-vk)-(w[1:]-w[:-1])/h; sell=np.full(n,-1e9); sell[:-1]=(-e[:-1]-vk)-(w[:-1]-w[1:])/h
        S=np.array([gen,buy,sell]); cur=S[np.where(mode==0,0,np.where(mode==1,1,2)),np.arange(n)]; best=S.max(0); new=np.array([0,1,-1])[S.argmax(0)]; new=np.where(best>cur+1e-9,new,mode); new[0]=-1; new[-1]=1
        if (new==mode).all(): break
        mode=new
    return e,w,e[mode==0].max(),it
for n in (601,1201,2401):
    e,w,Lh,it=fd(n); ex=np.cosh(ka*e)/(r*np.cosh(ka*L)); i=abs(e)<=L
    print("  finite differences n %d: edge %.4f (closed form %.4f), max error of w in the band %.1e, w(0) %.5f"%(n,Lh,L,abs(w-ex)[i].max(),np.cosh(0)/(r*np.cosh(ka*L))))
# (B)
rng=np.random.default_rng(1); dt=1e-3*L*L; M=20000; N=int(min(30/r/dt,6000)); fac=[.8,.9,1.,1.1,1.25]
E=np.array([rng.uniform(-L,L,M) for _ in range(1)]*(len(fac)+2)); P=np.zeros((len(fac)+2,M)); q4=[]
B=np.array([f*L for f in fac]+[L,L])[:,None]; psh=np.array([0]*len(fac)+[.15,.0])[:,None]; asy=np.array([0]*len(fac)+[0,.15*L])[:,None]
c=.5826*(2*dt)**.5  # shift of a discretely reflected boundary
def trade(E):
    dx=np.maximum(E-(B+asy-c),0)-np.maximum(-(B-asy-c)-E,0); return dx
def wf(e):  # closed-form value, continued outside the band by immediate trade to the edge
    a=abs(e); i=np.cosh(ka*np.minimum(a,L))/(r*np.cosh(ka*L)); g=np.maximum(a-L,0); return i+g*(L-vk)+g*g/2
W0=wf(E)
dx=trade(E); P+=dx*(E-dx/2)-vk*abs(dx); E-=dx
for k in range(N):
    E=E+(2*dt)**.5*rng.standard_normal(M); re=rng.random(M)<r*dt; U=rng.uniform(-L,L,M); E[:,re]=U[re]
    dx=trade(E); dx=dx+psh*dt*np.sign(E); P+=dx*(E-dx/2)-vk*abs(dx); E-=dx
T=N*dt; m=(P+wf(E)-W0)/T; base=m[2]
for j,nm in enumerate(["band x%.2f"%f for f in fac]+["band + interior rate","shifted band"]): d=m[j]-base; print("  sim %-22s corrected payoff %.4f +- %.4f; minus equilibrium order %+.4f +- %.4f"%(nm,m[j].mean(),m[j].std()/M**.5,d.mean(),d.std()/M**.5))
print("  (payoff per unit time over T=%.1f, plus [w(e_T)-w(e_0)]/T; the theorem says: at most %.5f, equality for the band x1)"%(T,Gam))
