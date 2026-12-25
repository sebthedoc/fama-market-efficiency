"""Checks for the condition. F' = (F b(e) + c(e))(1-F/v) - aF ; V' = k max(e,0) or k e - w V ; e = F - V - x (+ q S).
Correctors with lasting money: money w0, stake at most L*w, only while e > e0; dw = x(-de + y(e-e0)dt)."""
import random, math, sys
def run(a,b0,beta,gam,v,k,w,F0,V0=0.,e0=None,W=None,L=1.,y=.1,q=0.,M=2.,T=400.,dt=.004,twoside=False):
    F,V,wl,S,x=F0,V0,W,0.,0.
    free=lambda x,H:(F-V-x+q*H)/(1-q)      # S = H + e
    H=0.; e=free(0,H); 
    top=e; tail=[];n=int(T/dt)
    if e0 is not None:
        x=max(0,(F-V+q*H)-(1-q)*e0); x=min(x,L*wl) if W is not None else x; e=free(x,H)
    eo=e
    for i in range(n):
        ep=e if twoside else max(e,0.)
        dF=(F*(b0+beta*e)+gam*max(e,0.))*(1-F/v)-a*F if b0+beta*e>0 else gam*max(e,0.)*(1-F/v)-a*F
        F+=dF*dt; V+=(k*ep-w*V)*dt; H+=-(H+e)/M*dt
        if e0 is None: x=0.
        else:
            need=max(0.,(F-V+q*H)-(1-q)*e0)
            if W is None: x=need
            else:
                # solve stake and money together: wl_new = wl + x*(e-e_new) + x*y*(e-e0)dt
                xo=x; x=min(need,L*wl)
                for _ in range(3):
                    en=free(x,H); wn=max(0.,wl+xo*(e-en)+xo*y*(e-e0)*dt); x=min(need,L*wn)
                en=free(x,H); wl=max(0.,wl+xo*(e-en)+xo*y*(e-e0)*dt)
        e=free(x,H)
        top=max(top,e)
        if i>n*.75: tail.append(e)
    return dict(F=F,e=e,top=top,tmax=max(tail),tmin=min(tail),W=wl,x=x)
def star(a,b0,beta,gam,v,rho,cap):
    """largest value of G on (0,cap], minus a"""
    best=-9
    for i in range(1,2001):
        e=(cap if cap else v)*i/2000
        g=(b0+beta*e+gam/(1+rho))*(1-(1+rho)*e/v); best=max(best,g if 1-(1+rho)*e/v>0 else -9)
    best=max(best,b0+gam/(1+rho)) # limit e->0
    return best-a
part=sys.argv[1] if len(sys.argv)>1 else ""
if part=='save':
    print('1. price wins believers (b=0). a=.5 k=.3 w=.1 pool 20, F0=1; border 4, stable without correctors only from 12.8')
    for n in (3,5,6,8,10,14):
        r=run(.5,0,0,.5*n,20,.3,.1,1.); s=['%.3f'%run(.5,0,0,.5*n,20,.3,.1,1.,e0=c)['e'] for c in (.1,.5,1.)]
        print('n',n,'no correctors: e',round(r['e'],3),'F',round(r['F'],4),'top',round(r['top'],2),'| ample money, cap .1 .5 1:',s)
if part=='money':
    print('2. n=6, cap .5, lasting money W (stake L w, L=1, y=.1): end')
    for W in (.01,.1,1,3,6,8,10,12,15,20):
        r=run(.5,0,0,3.,20,.3,.1,1.,e0=.5,W=W,T=300); print('W',W,'e %.3f F %.3f top %.2f x %.2f money %.2f'%(r['e'],r['F'],r['top'],r['x'],r['W']))
if part=='rand':
    random.seed(5); cnt={}
    for i in range(110):
        a=random.uniform(.2,1); v=random.uniform(.5,3); b0=random.uniform(0,.95)*a; gam=random.choice([0,1])*random.uniform(0,2)*a; beta=random.choice([0,1])*random.uniform(0,5)*a/v
        w=random.uniform(.05,1.5); k=random.uniform(0,1)*w; rho=k/w; cap=random.choice([None,random.uniform(.02,.5)*v]); q=random.choice([0,.5])
        m=star(a,b0,beta,gam,v,rho,cap)
        if abs(m)<.04*a: continue
        es=[]
        for F0 in (.1*v,.5*v,.95*v): es.append(run(a,b0,beta,gam,v,k,w,F0,e0=cap,T=150/min(a,w,abs(m)/a if abs(m)<a else 1)*.6,dt=.02,q=q)['tmax'])
        if m>0:
            # steady start
            pass
        key=('T* holds' if m>0 else 'T* fails','some last' if max(es)>1e-3*v else 'all die')
        cnt[key]=cnt.get(key,0)+1
        if key==('T* fails','some last'): print('EXCEPTION',a,b0,beta,gam,v,k,w,cap,q,m,es)
    print('3.',cnt)
