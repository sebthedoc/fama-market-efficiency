"""The market of JOINED_THEOREM.md, many cases side by side. a=v=1. b(e)=b0+beta*e (cut at 0 and at e=1). Units: h=lam(z-1), dh/dt = mu*(rho*e - h) (nu=mu*rho).
Correctors: u = ln w + L*max(e,e0), du/dt = L*y*(e-e0)^+ - om. x=stake. No correctors: u=-1e6."""
import numpy as np
np.seterr(all='ignore')
def solve(B,h,u,p):
    n=B-h; e0,L=p['e0'],p['L']; room=np.maximum(n-e0,0); c=u+np.log(L)-L*n; q=np.minimum(c,0)
    for _ in range(9): X=np.minimum(np.exp(q),.999/L); q=np.minimum(q-(q-L*X-c)/(1-L*X),np.log(.999/L))
    x=np.where(n<=e0,0,np.where(np.log(L)+u-L*e0>=np.log(room),room,np.exp(q))); return n-x,x
def rate(S,p):
    B,h,u=S; e,x=solve(B,h,u,p); b=np.maximum(p['b0']+p['beta']*np.minimum(e,1),0)
    return np.array([B*(b*(1-B)-1),p['mu']*(p['rho']*e-h),p['L']*p['y']*np.maximum(e-p['e0'],0)-p['om']])
def u0(B,h,w,p):
    n=B-h; room=np.maximum(n-p['e0'],0); x=np.minimum(room,p['L']*w); return np.maximum(np.log(w),-1e6)+p['L']*np.maximum(n-x,p['e0'])
def run(S,p,T,dt,dead=None,tail=.2):
    """returns final state, dead flag (B below 'dead' at some time), swing of e over the last part"""
    S=np.array(S,float); N=int(T/dt); lo=np.full(S.shape[1],9.);hi=-lo; D=np.zeros(S.shape[1],bool)
    for i in range(N):
        a=rate(S,p);b=rate(S+dt/2*a,p);c=rate(S+dt/2*b,p);d=rate(S+dt*c,p);S=S+dt/6*(a+2*b+2*c+d)
        if dead is not None: D|=(S[0]<dead)&(S[1]>=-1e-9)
        if i>=N*(1-tail) and i%5==0: e,_=solve(*S,p); lo=np.minimum(lo,e);hi=np.maximum(hi,e)
    return S,D,lo,hi
def roots(b0,beta,s):   # (b0+beta e)(1-s e)=1 : e1<e2 (nan if none)
    A,Bq,C=beta*s,-(beta-b0*s),1-b0; d=np.sqrt(Bq*Bq-4*A*C); return (-Bq-d)/(2*A),(-Bq+d)/(2*A)
