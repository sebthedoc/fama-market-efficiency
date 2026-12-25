"""Log utility, total wealth K moves with gains, losses and bill. nu>0: units of nu; phi=f sqrt(nu)/w, F=e sqrt(nu)/w,
a=nu K/(A w^2), dl=chi/nu, l=la/nu. nu=0: units of la (l=1), phi fixed, iterate to rest.
p=position per wealth of those in. In and indifferent: p^2 S^2/2=dl-l B(1+pF); fall while open mu=S^2 p-l F/(1+pF).
phi F_phi + dl m a F_a - D(F_yy-F_y)=mu/S, y=ln a, D=S^2(u/a)^2/2, S=1/(1+u F_a)."""
import numpy as np,sys
def pstar(S,F,dl,l):
    lo=np.zeros_like(F);hi=np.sqrt(2*dl)/S
    for _ in range(50):
        p=(lo+hi)/2;y=1+p*F;v=.5*p*p*S*S-dl+l*(np.log(y)-1+1/y);lo=np.where(v<0,p,lo);hi=np.where(v<0,hi,p)
    return (lo+hi)/2
def step(F,phi,dphi,y,h,dl,l,dtmax,last=None):
    a=np.exp(y);u=np.maximum(phi-F,0);Fy=np.gradient(F,h);Fyy=np.zeros_like(F);Fyy[1:-1]=(F[2:]-2*F[1:-1]+F[:-2])/h**2
    S=1/(1+u*Fy/a);ps=pstar(S,F,dl,l);sc=u/a>ps;p=np.where(sc,u/a,ps);m=(u/a)/p
    mu=S*S*p-l*F/(1+p*F);D=.5*(S*u/a)**2
    dt=min(.4*h*h/max(D.max(),1e-9),dtmax)
    if last is not None: dt=min(dt,last)
    rhs=D*(Fyy-Fy)-dl*m*Fy+mu/S;c=np.where(sc,S/a,0)
    ph=phi*np.exp(dt) if dphi else phi
    Fn=np.minimum((F+dt*(rhs+c*F+(c*(ph-phi))))/(1+dt*c),ph)
    return Fn,ph,dt,dict(S=S,mu=mu,m=m,p=p,sc=sc,Smin=(1+u*Fy/a).min(),Fy=Fy,Fyy=Fyy)
def grid(n): y=np.linspace(-7,7,n);return y,y[1]-y[0]
def fading(dl,l,phis,n):
    y,h=grid(n);phi=np.sqrt(2*dl)/(1+l)*.9;F=np.full(n,phi);out={}
    for t in [t for t in phis if t>phi]:
        while phi<t*(1-1e-12): F,phi,dt,q=step(F,phi,True,y,h,dl,l,.002,np.log(t/phi))
        out[t]=(F.copy(),step(F,phi,True,y,h,dl,l,.002)[3])
    return y,out
def standing(dl,phi,n,T=60,F0=None):
    y,h=grid(n);F=np.full(n,phi*.999) if F0 is None else F0.copy();t=0
    while t<T:
        G,_,dt,q=step(F,phi,False,y,h,dl,1.,.01);t+=dt;ch=np.abs(G-F).max()/dt;F=G
        if ch<1e-7: break
    return y,F,q,ch
SH=[.03,.1,.3,1,3,10,30,100]
I=lambda y,q:[round(float(np.interp(np.log(s),y,q)),3) for s in SH]
if __name__=='__main__':
    if sys.argv[1]=='fade':
        dl,l,n=float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]);y,o=fading(dl,l,[.5,1.,2.,3.,5.],n);print('chi/nu',dl,'la/nu',l,'grid',n,'a=',SH)
        for t,(F,q) in o.items(): print(' phi',t,'e/f',I(y,F/t),'\n   open rate/nu',I(y,q['mu']/F),'\n   share in',I(y,q['m']),'\n   S',I(y,q['S']),'least 1/S %.3f'%q['Smin'])
    else:
        dl,phi,n=float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]);y,F,q,ch=standing(dl,phi,n)
        print('nu=0 chi/la',dl,'phi',phi,'grid',n,'rest %.1e'%ch,'a=',SH);print('   e/f',I(y,F/phi),'\n   open fall per la*e',I(y,q['mu']/F),'\n   share in',I(y,q['m']),'least F_yy-F_y %.2e'%(q['Fyy']-q['Fy'])[2:-2].min())
