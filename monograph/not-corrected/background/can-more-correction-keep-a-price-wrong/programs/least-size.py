from condition import *
# joined theorem's own example (c=0): b0=.5, beta=8, a=v=1, lam=.5, n=mu(1+3e): k = lam*3*mu = 1.5 mu, w = mu
for mu in (.02,.1,.2):
    print('mu',mu,[('no corr' if c is None else 'cap %.2f'%c, '%.3f'%run(1.,.5,8.,0.,1.,1.5*mu,mu,F0,e0=c,T=300,dt=.005)['tmax']) for F0 in (.45,.6,.9) for c in (None,.10,.15)])
# least error as e_c: h,M,g,c,d
for h,M,g,c,d in ((.01,1,.03,.01,.04),(.01,.5,.04,.01,.04)):
    e=(h+M*(g-c))/(d+M*(d-g+c)); print(e, d*e-h, M*(1+e)*(g-c-d*e/(1+e)))
# units that come anyway: pace c1, and a cap below the least size
def pace(n,cap,F0,a=.5,k=.1,w=.6,v=20.,c1=.6,T=300,dt=.004):
    F,V=F0,c1/w
    for i in range(int(T/dt)):
        e=F-V; e=min(e,cap) if cap else e
        F+=(a*n*max(e,0)*(1-F/v)-a*F)*dt; V+=(k*max(e,0)+c1-w*V)*dt
    return e
n=3;n0=1+.1/.6;f=[(e,.5*n*e*(1-(n0*e+1)/20)/(n0*e+1)) for e in [i*.01 for i in range(1,1500)]]
print('least size',min(e for e,g in f if g>=.5),'greatest',max(e for e,g in f if g>=.5)); print([(cap,round(pace(n,cap,8.),3)) for cap in (None,.3,.5,.7,1.)])
