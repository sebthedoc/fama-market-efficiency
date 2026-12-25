"""Borrowing cap, position <= theta_max x wealth. Units: x=nu f/h, X=nu e/h, a=nu K/(gamma A w^2), c=theta_max/theta0,
theta0=sqrt(2 chi/gamma)/w. argv: lead | full DELTA C | step"""
import sys,numpy as np
def lead(xs,a,c,n=200000):
    """Leading order: X_T in Phi((x-X)/a), T=ln x, implicit steps; returns X and rate/nu at xs"""
    eta=1. if c>=1 else (c+1/c)/2; T=np.linspace(np.log(.5),np.log(max(xs)*1.0001),n);h=T[1]-T[0];X=np.empty(n);X[0]=.5
    for i in range(1,n):
        x=np.exp(T[i]); Y=X[i-1]+h*eta                         # ample
        if Y>=x: Y=x                                            # nobody
        elif c>1 and x-Y>a: Y=(X[i-1]+h*x/a)/(1+h/a)            # short, inside the cap
        X[i]=max(Y,x-a*c)
    r=np.gradient(X,T)/X; return np.interp(np.log(xs),T,X),np.interp(np.log(xs),T,r),T,X
def half(x,a,c):
    _,_,T,X=lead([x],a,c,40000);X0=np.interp(np.log(x),T,X);return (np.log(x)-np.interp(X0/2,X,T))/np.log(2)
def full(dl,c,phis,n=161):
    """Log utility, moving wealth: F=max(PDE step, phi-a Th), Th=c sqrt(2dl); wealth a up to where Th^2 a=.95"""
    Th=c*np.sqrt(2*dl);y=np.linspace(-6,min(np.log(.95/Th**2),6),n);h=y[1]-y[0];a=np.exp(y)
    phi=.99*np.sqrt(2*dl);F=np.full(n,phi);out={};phis=sorted(phis)
    while phis:
        u=np.maximum(phi-F,0);Fy=np.gradient(F,h);Fyy=np.zeros(n);Fyy[1:-1]=(F[2:]-2*F[1:-1]+F[:-2])/h**2
        den=1+u*Fy/a
        if den.min()<.02: out['break']=phi;break
        S=1/den;t0=np.sqrt(2*dl)/S;need=np.where(t0<=Th,t0,dl/(Th*S*S)+Th/2);hold=np.minimum(t0,Th)
        q=u/a;M=np.where(q>hold,np.maximum(q,need),need);m=np.minimum(q/hold,1)
        D=.5*S**2*q**2;dt=min(.4*h*h/max(D.max(),1e-9),.001);last=np.log(phis[0]/phi);hit=dt>=last;dt=min(dt,last);ph=phi*np.exp(dt)
        rhs=D*(Fyy-Fy)-dl*m*Fy;sc=(q>hold)&(q>=need)
        G=np.where(sc,(F+dt*(rhs+S*ph/a))/(1+dt*S/a),F+dt*(rhs+S*M))
        F=np.maximum(np.minimum(G,ph),ph-a*Th);cap=F<=ph-a*Th+1e-12;phi=ph
        if hit:
            L=Th*Th*a;rate=np.where(cap,(phi-dl*a*Th)/(1-np.minimum(L,.999))/F,S**2*M/F)
            rate=np.where(phi-F<1e-10,1.,rate);out[phis.pop(0)]=(a,F.copy(),rate,cap,m.copy(),L)
    return out
if __name__=='__main__':
    k=sys.argv[1]
    if k=='lead':
        A=[.1,.3,.6,1,2,4,8,16]
        for c in (.5,1.,2.,4.):
            print('c',c,'a =',A)
            for x in (5,10,20):
                R=[lead([x],a,c,40000)[:2] for a in A]
                print('  x',x,'X',[round(float(r[0][0]),2) for r in R],'rate',[round(float(r[1][0]),2) for r in R],'half/own',[round(float(half(x,a,c)),2) for a in A])
    if k=='full':
        dl,c=float(sys.argv[2]),float(sys.argv[3]);ph=[x*np.sqrt(2*dl) for x in (5,10,20)];o=full(dl,c,ph)
        if 'break' in o: print('BREAK',o['break'])
        for p in ph:
            if p in o:
                a,F,R,cap,m,L=o[p];A=[z for z in (.1,.3,.6,1,2,4,8,16) if z<a[-1]];g=lambda q:[round(float(np.interp(np.log(z),np.log(a),q)),2) for z in A]
                print('chi/nu',dl,'c',c,'x %.0f'%(p/np.sqrt(2*dl)),'cap binds up to a=%.2f'%(a[cap].max() if cap.any() else 0),'there L=%.2f'%(L[cap].max() if cap.any() else 0),'| a',A,'X',g(F/np.sqrt(2*dl)),'rate',g(R))
    if k=='step':
        rng=np.random.default_rng(0);nu,w,chi,th,f,K=.5,.16,.02,3.,.3,.03;dt=1e-3;z=rng.normal(size=4000000);z=np.r_[z,-z]   # A=1
        f1=f*(1-nu*dt);e=f-th*K                       # e1=f1-th K1, K1=K+th K(-(e1-e)-w z)-chi K dt
        e1=(f1-th*(K+th*K*(e-w*np.sqrt(dt)*z)-chi*K*dt))/(1-th*th*K)
        print('fall: simulated %.4f formula %.4f'%((e-e1.mean())/dt,(nu*f-chi*th*K)/(1-th*th*K)),'risk/w: %.4f formula %.4f'%((e1-e+w*np.sqrt(dt)*z).std()/np.sqrt(dt)/w,1/(1-th*th*K)))
