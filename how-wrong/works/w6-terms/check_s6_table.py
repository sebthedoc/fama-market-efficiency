# Work 6, end of Section 6: the steady linear outcome solved as algebraic equations. Gives the table and the four test cases. The noise has size one.
import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"): os.environ[v]="1"
import numpy as np
from scipy.optimize import root, brentq
# state (e,d,n), d=D/T hidden joint position per unit of capacity, n own position; J=s'Ms/2, y=e+J_n
def env(al,th,S,a):  # step 1: V, G from the closed relations
    c=(1+th/a)/al; G=-a*c+np.sqrt(a*a*c*c+S); return G*c,G
def mats(x,T,S,a):
    M=np.array([[x[0],x[1],x[2]],[x[1],x[3],x[4]],[x[2],x[4],x[5]]]); al=T*(1+x[2]); th=-(x[4]+x[5])
    V,G=env(al,th,S,a); F=np.array([[-a-G*al,G*th*T,0],[al/T,-th,0],[0,0,0.]])
    return M,al,th,V,G,F
def res(x,T,S,a,g):
    M,al,th,V,G,F=mats(x,T,S,a); D=np.array([[S**.5,-G],[0,0],[0,0]]); K=D.T@M; K[0,2]+=S**.5
    h=M[2].copy(); h[0]+=1; R=M@F+F.T@M+np.outer(h,h)-g*K.T@K
    return R[np.triu_indices(3)]
def solve(g,k,S,a=1.):
    def one(T,x0):
        s=root(res,x0,args=(T,S,a,g),tol=1e-13,method='hybr',options=dict(xtol=1e-13,maxfev=20000)); return s.x,abs(s.fun).max()
    def offer(T):
        nonlocal x
        x,e=one(T,x); M,al,th,V,G,F=mats(x,T,S,a); D=np.array([[S**.5,-G],[0,0],[0,0]]); return .5*np.trace(D.T@M@D)-k
    T=S**.5/(2*k); th=S*(g/(2*k*a))**.5; mn=-(g*S)**.5; x=np.array([k/S,0,0,0,-th-mn,mn])
    # walk in g from small to the wanted value
    for gg in np.geomspace(min(g,1e-3),g,25):
        x[4]*=1.; s=root(res,x,args=(T,S,a,gg),tol=1e-13)
        if s.success: x=s.x
    T0=T; f0=offer(T0)
    for _ in range(60):
        T1=T0*1.0001; f1=offer(T1); T2=T0-f0*(T1-T0)/(f1-f0); T0=max(T2,.5*T0); f0=offer(T0)
        if abs(f0)<1e-13: break
    return T0,x,abs(res(x,T0,S,a,g)).max(),f0
def report(g,k,S,a=1.):
    T,x,e,f=solve(g,k,S,a); M,al,th,V,G,F=mats(x,T,S,a); ev=np.sort(-np.linalg.eigvals(F[:2,:2]).real); r=(2*g*k*a)**.5
    print(f"g {g:<7g} k {k:<7g} V0 {S/2/a:<5g}| V/2k {V/2/k:.4f} formula {1+S/2/k*(2*g*k/a**3)**.5:.4f} | rent/(G/2T) {k*2*T/G:.4f} al/T {al/T:.4f} G2/S {G*G/S:.3f} | theta {th:.4f} formula/true {S*(g/(2*k*a))**.5/th:.3f} | slow rate/r {ev[0]/r:.3f} exact/(a th/(G al)) {ev[0]*G*al/(a*th):.3f}| second part formula/true {S*(2*g*k/a**3)**.5/(V-2*k):.3f} | res {e:.0e} {f:.0e} T {T:.2f}")
    return V,T,al,th,G
print("== the table, steady: k=.02 a=1")
for g in(1,.1,.01,.001):
    for V0 in(.25,.5,1,2): report(g,.02,2*V0)
print("== the four cases of the check of the derivation (rents as printed there)")
for c in((1,.01345,1),(.1,.01803,1),(.01,.01806,.5),(.01,.01941,2)): report(*c)
print("== limit: gk/a and k/V0 both small"); 
for j in(1,.1,.01,.001,.0001): report(j,.02*j**.5 if 0 else .002,1)
print("== limit: gk/a small, 2k/V0 fixed at .8")
for g in(1e-2,1e-4,1e-6): report(g,.2,1)
print("== rents falling at g=1, Sigma=1"); 
for k in(.0135,.0045,.0004): report(1,k,1)
print("== how fast second moments settle with fixed al, th: slowest rate over r")
for g,k,S in((.01,.02,2.),(.001,.02,2.)):
    T,x,e,f=solve(g,k,S); M,al,th,V,G,F=mats(x,T,S,1.); h=G; z=al*h/th
    def rhs(p): V,h,z=p; q=al*V-th*h; w=al*h-th*z; return np.array([S-2*V-q*q, q-h-q*w, 2*w-w*w])
    p=np.array([V,h,z]); J=np.array([(rhs(p+np.eye(3)[i]*1e-6*p[i])-rhs(p-np.eye(3)[i]*1e-6*p[i]))/(2e-6*p[i]) for i in range(3)]).T
    print(g,"stationary residual",abs(rhs(p)).max(),"rates/r",np.sort(-np.linalg.eigvals(J).real)/(2*g*k)**.5)
