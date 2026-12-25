# reserve that drains: how long does the held error stand? rule money, L=.1,y=.2,e0=.5 ; W'=-om W - loss
from math import log
def go(W,om,L=.1,y=.2,e0=.5,a=.5,k=.3,w=.1,v=20,n=6,T=600,dt=.002):
    F,V=1.,0.; x=max(0,F-V-e0); e=F-V-x; t=0; left=None
    while t<T:
        F+=(a*n*max(e,0)*(1-F/v)-a*F)*dt; V+=(k*max(e,0)-w*V)*dt
        need=max(0,F-V-e0); xo=x; x=min(need,L*W)
        for _ in range(3):
            en=F-V-x; Wn=max(0,W*(1-om*dt)+xo*(e-en)+xo*y*(e-e0)*dt); x=min(need,L*Wn)
        en=F-V-x; W=max(0,W*(1-om*dt)+xo*(e-en)+xo*y*(e-e0)*dt); e=en; t+=dt
        if left is None and e>e0*1.1: left=t; top=e
        if left: top=max(top,e)
        if e<=0: return left,t,top
    return left,None,None
for om in (.01,.02,.05):
    for W in (30,100): print('drain',om,'money',W,'held until, end, top',go(W,om),'sum ln(LW/0.609)/om = %.0f'%(log(.1*W/.609)/om))
