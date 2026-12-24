# checks for Section N5 (sigma=1, q=1). floating point
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import solve_continuous_lyapunov as lyap
rng=np.random.default_rng(5);d=lambda f,x,h=1e-6:(f(x+h)-f(x-h))/2/h
# 1 one-dimensional prices
e1=e2=e3=0;conc=0;ident=0;rent=0
for _ in range(500):
    a,S=np.exp(rng.normal(0,.5,2));V0=S/2/a;V=V0*rng.uniform(.05,.95);T=np.exp(rng.normal(0,1));k=V0/2*rng.uniform(.01,.99)
    c=lambda v:np.sqrt(S-2*a*v);W0=c;WT=lambda v:c(v)-c(v)**2/(2*T*v);Wk=lambda v:c(v)*(1-np.sqrt(2*k/v));h=1e-6*V0
    r=lambda x,y:abs(x-y)/(1+abs(y))
    e1=max(e1,r(d(W0,V,h),-a/c(V)));eT=S/(2*T*V*V)-a/c(V);e2=max(e2,r(d(WT,V,h),eT))
    e3=max(e3,r(d(Wk,V,h),(np.sqrt(2*k)*S/(2*V**1.5)-a)/c(V)))
    vv=np.linspace(.003,.999,3000)*V0;conc=max(conc,np.diff(Wk(vv),2).max())
    # sponsored linear equilibrium: beta=c/V, lam=c, omega=(1-beta/T)/lam, beta^2/2T=eta+a*omega
    be=c(V)/V;om=(1-be/T)/c(V);ident=max(ident,r(be*be/2/T,eT+a*om))
    # payoff in equilibrium omega(S+lam^2)/2 = W_T-eta V
    ident=max(ident,r(om*(S+c(V)**2)/2,WT(V)-eT*V))
    k1=k*rng.uniform(.1,1);T1=c(V)/np.sqrt(2*k1*V);cost=c(V)**2/(2*T1*V)+k*T1;q=np.sqrt(k/k1);rent=max(rent,r(cost,c(V)*np.sqrt(2*k/V)*(q+1/q)/2))
print('eta free, T, k: max rel err',e1,e2,e3,'| largest 2nd difference of W_k (2k<V0)',conc,'| equilibrium identities',ident,'| rent subsidy',rent)
kk=1.3;f=lambda v:np.sqrt(1-v)*(1-kk/np.sqrt(v));print('2k=1.69 V0: second derivative of W_k at .98:',(f(.981)-2*f(.98)+f(.979))/1e-6)
# 2 order two, exact error, all V
def two(b,c):
    v0=1/(2*b*c);m0=(-b+np.sqrt(b*b+4*c))/2;VL=2*m0/(2*c)**2;D=lambda m:m*m+b*m+c;mx=0
    A=np.array([[0,1],[-c,-b]]);Q=np.diag([0,1.])
    for t in(.02,.1,.3,.5,.7,.9,.98):
        V=t*v0
        if V>=VL: W=np.sqrt(2*b*(v0-V));eta=-b/W;tag='line'
        else:
            lo,hi=m0,1e6
            for _ in range(200):
                m=np.sqrt(lo*hi);lo,hi=(m,hi) if 2*m/D(m)**2>V else(lo,m)
            W=2*m/D(m);eta=(m*m-c)*D(m)/(3*m*m+b*m-c);tag='curve'
        # sdp: P=[[V,p],[p,s]], K=[[2p, s-cV-bp],[.,1-2cp-2bs]]>=0, maximise 2p
        g=lambda x:-2*x[0]
        cons=[{'type':'ineq','fun':lambda x:2*x[0]*(1-2*c*x[0]-2*b*x[1])-(x[1]-c*V-b*x[0])**2},{'type':'ineq','fun':lambda x:1-2*c*x[0]-2*b*x[1]},{'type':'ineq','fun':lambda x:V*x[1]-x[0]**2},{'type':'ineq','fun':lambda x:x[0]}]
        best=0
        for s in range(12):
            r=minimize(g,rng.uniform(0,.5,2)*[1/(2*c),1/(2*b)],constraints=cons,method='SLSQP',options=dict(ftol=1e-15,maxiter=800))
            if min(q['fun'](r.x) for q in cons)>-1e-9: best=max(best,-r.fun)
        print(f'  b={b} c={c} V/v0={t}: W0 formula {W:.6f} sdp {np.sqrt(best):.6f} eta {eta:+.4f} {tag}')
two(2,1);two(.6,1)
# 3 vector effort: order two, rank-two K by fast switching; X = tr(P^-1 K)
A=np.array([[0,1],[-1,-2.]]);Q=np.diag([0,1.]);l=np.array([1,0])
Sg=lyap(A,-Q);P=.35*Sg+.65*lyap(A,-Q+np.outer(*(2*[np.array([.25,.1])])))
K=A@P+P@A.T+Q;print('eig K',np.linalg.eigvalsh(K),'eig P',np.linalg.eigvalsh(P))
u=K@l/np.sqrt(l@K@l);M=K-np.outer(u,u);w,U=np.linalg.eigh(M);m=np.sqrt(max(w[1],0))*U[:,1]
for per in(.2,.05,.0125):
    p=P.copy();dt=per/40;N=int(12/dt);ac=np.zeros(3);cnt=0
    for i in range(N):
        n=u+m if (i//20)%2 else u-m
        if i>N//2 and (i-N//2)<=((N-N//2-1)//40)*40: ac+=[p[0,0],l@n,n@np.linalg.solve(p,n)];cnt+=1
        f=lambda z:A@z+z@A.T+Q-np.outer(n,n)
        k1=f(p);k2=f(p+dt/2*k1);p=p+dt*k2
    print('  period',per,'V,m,X simulated',ac/cnt,'formula',P[0,0],np.sqrt(l@K@l),np.trace(np.linalg.solve(P,K)))
# 4 two states: F''_omega for many omega: numerical rank
from scipy.integrate import solve_ivp
def score(om,a=1.):
    lo,hi=om,om+a+1
    def run(G):
        ev=lambda y,z:z[0]-1e-9;ev.terminal=True
        # z=D^2, v ; (D^2)'=2D(-2 om y-av)-a y
        return solve_ivp(lambda y,z:[2*np.sqrt(max(z[0],1e-30))*(-2*om*y-a*z[1])-a*y,1/(2*np.sqrt(max(z[0],1e-18)))],(0,1),[G*G,0],events=ev,rtol=1e-10,atol=1e-13,dense_output=True)
    for _ in range(50):
        G=(lo+hi)/2;s=run(G)
        if s.status==1 and s.t[-1]<1-1e-9: lo=G
        else: hi=G
    s=run(hi);y=np.linspace(0,.97,200);return hi,1/(2*np.sqrt(s.sol(y)[0]))
R=[];
for om in(0,.25,.5,1,2,4,8,16): G,h=score(om);R.append(h/np.linalg.norm(h));om==0 and print('two states: Gamma(0)=',G)
print('singular values of eight best-score curvatures',np.linalg.svd(np.array(R))[1])
