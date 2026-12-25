"""Own check of KEEPERS.md 1(a),1(b). a=.5 k=.3 w=.1 v=20 gam=3 e0=.5 y=.2 ; stake L*W0=10, drain om."""
from math import exp,log
a,k,w,v,g,e0,y=.5,.3,.1,20.,3.,.5,.2; Fs,Vs=60/23,1.5
def path(eps,om,LW,L=.1,dt=.002,Tm=400):
    """from the held state: e=e0+eps*exp(y t), money falls by om, until stake needed meets L*W; then all money staked"""
    F,V,t=Fs,Vs,0.; m=0
    # returns max of need/available along the free path (need x=F-V-e)
    best=(0,0,0,0,0)
    while t<Tm:
        e=e0+eps*exp(y*t); x=F-V-e
        if x<=0: break
        r=x/(LW*exp(-om*t))
        if r>best[0]: best=(r,t,F,V,e)
        F+=(g*e*(1-F/v)-a*F)*dt; V+=(k*e-w*V)*dt; t+=dt
    return best
def full(b,om,LW,L=.1,dt=.0005):
    _,t,F,V,e=b; X=LW*exp(-om*t); pk=e; low=9; X0=X; t0=t
    while e>0:
        # X'=L*[X(-e'+y(e-e0))]-om X ; e=F-V-X
        dF=g*e*(1-F/v)-a*F; dV=k*e-w*V
        dX=(L*X*(-(dF-dV)+y*(e-e0))-om*X)/(1-L*X); de=dF-dV-dX; low=min(low,-de+y*(e-e0))
        F+=dF*dt;V+=dV*dt;X+=dX*dt;e+=de*dt;t+=dt;pk=max(pk,e)
    return t,pk,low,X/(X0*exp(-om*(t-t0)))-1
for om in (.02,.05,.1):
    lo,hi=-60.,0.
    for _ in range(45):
        mid=(lo+hi)/2
        if path(exp(mid),om,10.)[0]>1: lo,hi=lo,hi if False else hi; 
        r=path(exp(mid),om,10.)[0]
        # a smaller eps puts the rise later, when less money is left
        if r>1: lo=mid
        else: hi=mid
    b=path(exp(hi),om,10.); tr=log(10/(14/23))/om; f=full(b,om,10.)
    print('om',om,'rule date %.1f'%tr,'all money staked from %.1f'%b[1],'e there %.2f'%b[4],'ends %.1f peak %.2f least pay of a unit %.4f gain %.3f'%f)
def burst(F,V,T,n=20000):
    dt=T/n; mn=9
    for i in range(n):
        e=e0*(1-exp(-y*(T-(i+.5)*dt))); mn=min(mn,F-V-e); F+=(g*e*(1-F/v)-a*F)*dt; V+=(k*e-w*V)*dt
    return F-V,mn
lo,hi=1.4,1.77
prev=None
for i in range(1,60):
    T=i*.05; z=burst(Fs,Vs,T,2000)[0]
    if prev and prev>0>=z:
        lo,hi=T-.05,T
        for _ in range(40):
            m=(lo+hi)/2
            if burst(Fs,Vs,m,4000)[0]>0: lo=m
            else: hi=m
        print('joint drop: T %.4f, error after it %.4f, least stake %.4f'%(hi,e0*(1-exp(-y*hi)),burst(Fs,Vs,hi)[1]))
    prev=z
T=log(Fs/Vs)/.4; I=Fs/a*(1-exp(-a*T))-Vs/w*(1-exp(-w*T)); print('end it: years %.3f, bill %.4f once; bill of holding it %.4f a year'%(T,.1*I,.1*14/23))
