"""Log utility, deterministic mistake, total wealth K. phi=f/v, F=e/v, a=nu K/(A w^2), v=w/sqrt(nu), dl=chi/nu.
phi F_phi + dl m a F_a = S T + S^2 u^2 F_aa/2, u=phi-F, S=1/(1+u F_a), T=max(u/a, sqrt(2dl)/S), m=(u/a)/T, F<=phi.
Expected fall per year over nu v is S^2 T. March upward in ln phi."""
import numpy as np
def march(dl,phis,lo=-7,hi=7,n=281,phi0=None):
    y=np.linspace(lo,hi,n);h=y[1]-y[0];a=np.exp(y);phi=phi0 or (np.sqrt(2*dl) if dl else 1e-3)
    F=np.full(n,phi) if dl else phi/(1+a); out={}; phis=sorted(phis)
    def terms(F,phi):
        u=np.maximum(phi-F,0);Fy=np.gradient(F,h);Fyy=np.zeros(n);Fyy[1:-1]=(F[2:]-2*F[1:-1]+F[:-2])/h**2
        den=1+u*Fy/a; S=1/den; T=np.maximum(u/a,np.sqrt(2*dl)/S); m=(u/a)/T
        return u,Fy,Fyy,S,T,m,den.min()
    while phis:
        u,Fy,Fyy,S,T,m,dm=terms(F,phi)
        if dm<=0.02: out['break']=phi;break
        D=.5*S**2*(u/a)**2
        dt=min(.2*h*h/max(D.max(),1e-9),.2*a[0],.002); 
        # stiff term u/a treated implicitly at small a
        dt=min(.4*h*h/max(D.max(),1e-9),.002)
        last=np.log(phis[0]/phi); hit=dt>=last; dt=min(dt,last)
        rhs=D*(Fyy-Fy)-dl*m*Fy
        sc=u/a>=np.sqrt(2*dl)/S
        ph=phi*np.exp(dt)
        F=np.where(sc,(F+dt*(rhs+S*ph/a))/(1+dt*S/a),F+dt*(rhs+S*T)); F=np.minimum(F,ph)
        F[0]=min(F[0],ph); phi=ph
        if hit:
            u,Fy,Fyy,S,T,m,dm=terms(F,phi);out[phis.pop(0)]=(a.copy(),F.copy(),S.copy(),S**2*T/F,m.copy(),(u/a)*S*S*T-dl*m)
    return out
if __name__=='__main__':
    import sys
    dl=float(sys.argv[1]); ph=[float(x) for x in sys.argv[2].split(',')]
    show=[.03,.1,.3,1,3,10,30,100]
    for n in (141,281):
        o=march(dl,ph,n=n);print('chi/nu',dl,'grid',n,'break' in o and 'BREAK at phi=%.3f'%o['break'] or '')
        for p in ph:
            if p in o:
                a,F,S,R,m,g=o[p];I=lambda q:[round(float(np.interp(np.log(s),np.log(a),q)),3) for s in show]
                print(' phi',p,'e/f',I(F/p),'\n    rate/nu',I(R),'\n    risk S',I(S),'\n    share in',I(m),'\n    K growth/nu',I(g))
