"""Section N1: maximise J on a grid (concave form (oc:eq:L)); check Euler/HJB equation; mean error at the end."""
import numpy as np, cvxpy as cp, sys
def run(T,Sig,a,kind,n=1500):
    if kind=='exp':
        L=12.;t=L*np.linspace(0,1,n+1)**1.5;w=np.exp(-t)
    else:
        L=1.;t=1-(1-np.linspace(0,1,n+1))**1.5;w=np.ones(n+1)
    d=np.diff(t);wm=np.sqrt(w[1:]*w[:-1]);S=cp.Variable(n+1);Sm=(S[1:]+S[:-1])/2
    h=Sig-2*a*Sm-cp.multiply(S[1:]-S[:-1],1/d)
    J=cp.sum(cp.multiply(wm*d,cp.sqrt(h)))
    cons=[S[0]==1,h>=0,S>=0]
    if T<np.inf:
        # -(1/2T) int w (Sig/S -2a -(ln S)')
        dw=np.r_[wm,0]-np.r_[0,wm]     # sum wm_i (lnS_{i+1}-lnS_i) = -sum_{i} lnS_i dw_i , interior dw<=0
        J=J+1/(2*T)*(2*a*np.sum(wm*d)+cp.sum(cp.multiply(-dw[1:-1],cp.log(S[1:-1])))+wm[-1]*cp.log(S[-1]))
        if Sig>0:J=J-Sig/(2*T)*cp.sum(cp.multiply(wm*d,cp.inv_pos(Sm)))
    p=cp.Problem(cp.Maximize(J),cons);p.solve(solver=cp.CLARABEL)
    s=S.value;H=h.value;sm=(s[1:]+s[:-1])/2;tm=(t[1:]+t[:-1])/2
    A=wm*(1/np.sqrt(np.maximum(H,1e-300))-(0 if T==np.inf else 1/(T*sm)));beta=np.sqrt(np.maximum(H,0))/sm
    dA=np.diff(A)/np.diff(tm);r=2*a*A-(0 if T==np.inf else wm*beta**2/T);rm=(r[1:]+r[:-1])/2
    k=slice(n//10,(6*n)//10)
    res=np.mean(abs(dA-rm)[k])/np.mean((abs(rm)+A[1:])[k])
    end=np.sum(-np.diff(w)*sm)+w[-1]*s[-1]
    return p.value,end,res,A[k].min()
if __name__=='__main__':
    for T in(np.inf,10.,3.,1.):
        o=[]
        for Sig,a in((0,0),(1,.5)):
            for kind in('exp','fix'):
                if T==np.inf and Sig>0: o.append('none');continue
                v=run(T,Sig,a,kind);o.append('J=%.4f end=%.4f res=%.1e Amin=%.2g'%v)
        print(T,' | '.join(o),flush=True)
    for n in(400,3000):print('grid',n,'T=1 news exp',run(1.,1,.5,'exp',n)[:3])
    t=np.linspace(0,40,4000001);w=.5*np.exp(-t)+.5*np.exp(-10*t);print('mixture',1-np.trapezoid(w**3,t)/np.trapezoid(w**2,t))
