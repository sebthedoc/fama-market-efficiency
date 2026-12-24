"""Section N19: (1) long-run matrix problem: maximiser, rank of K, equilibrium equations. (2) two states: best score, error."""
import numpy as np, cvxpy as cp
from scipy.linalg import solve_continuous_lyapunov as ly
from scipy.integrate import solve_ivp
def gauss(A,Q,l,T):
    n=len(l);P=cp.Variable((n,n),symmetric=True);K=A@P+P@A.T+Q;R=np.linalg.cholesky(Q+1e-14*np.eye(n)) if np.linalg.matrix_rank(Q)==n else None
    if R is None:
        e,U=np.linalg.eigh(Q);R=U[:,e>1e-9]*np.sqrt(e[e>1e-9])
    f=cp.sqrt(l@K@l)-(sum(cp.matrix_frac(R[:,j],P) for j in range(R.shape[1]))+2*np.trace(A))/(2*T)
    p=cp.Problem(cp.Maximize(f),[K>>0]);p.solve(solver=cp.CLARABEL,tol_gap_abs=1e-11,tol_gap_rel=1e-11,tol_feas=1e-11)
    P=P.value;K=A@P+P@A.T+Q;e,U=np.linalg.eigh(K);u=U[:,-1]*np.sqrt(e[-1]);u*=np.sign(l@u);Pi=np.linalg.inv(P)
    X=ly(A.T,-Pi@Q@Pi/(2*T));Y=X-Pi/(2*T)
    r1=np.linalg.norm(l-2*Y@u-Pi@u/T);r2=np.linalg.norm(Y@A+A.T@Y+np.outer(Pi@u,Pi@u)/(2*T))
    return p.value,l@P@l,e,np.linalg.eigvalsh(Y).min(),r1,r2
smooth=(np.array([[-1.,1.],[0,-1.]]),np.diag([0,4.]),np.array([1.,0]))   # mu'=-mu+v, dv=-v dt+2dW: Var mu=1
two=(np.diag([-.2,-3.]),np.diag([.2,3.]),np.array([1.,1.]))              # two independent sources, Var mu=1
for nm,m in(('smooth',smooth),('two sources',two)):
    Pinf=ly(m[0],-m[1]);print(nm,'Var mu',m[2]@Pinf@m[2])
    for T in(1.,10.,100.):
        v=gauss(*m,T);print('  T %5g profit %.5f error %.5f eig K %s minY %.1e eq.residuals %.1e %.1e'%(T,v[0],v[1],np.array2string(v[2],precision=6),v[3],v[4],v[5]))
# (2) two states, a=sigma=1, omega=0. Unknown D=1/(2G''), g=G'
def shoot(Gam,T,ret=False):
    def rhs(y,g):
        D=Gam-y*g[0]+y*np.arctanh(y)/T
        return [1/(2*D)]
    ev=lambda y,g:Gam-y*g[0]+y*np.arctanh(y)/T-1e-7
    ev.terminal=True
    s=solve_ivp(rhs,(0,1-1e-9),[0.],events=ev,rtol=1e-10,atol=1e-12,method='LSODA',dense_output=ret);return s
for T in(1.,10.,100.):
    lo,hi=1e-3,3.
    for _ in range(60):
        m=(lo+hi)/2
        if shoot(m,T).status==1: lo=m
        else: hi=m
    s=shoot(hi,T,True);y=1-np.geomspace(1,1e-5,40001);D=hi-y*s.sol(y)[0]+y*np.arctanh(y)/T;c=2*D
    J=np.exp(-np.r_[0,np.cumsum(((2*y/c**2)[1:]+(2*y/c**2)[:-1])/2*np.diff(y))]);lam=2*J/c**2
    I=lambda f:np.trapezoid(f,y);Z=I(lam);print('two states T',T,'profit %.5f'%hi,'check %.5f'%((I(lam*c)-I(lam*y*np.arctanh(y))/T)/Z),'error %.5f'%(1-I(lam*y*y)/Z))
