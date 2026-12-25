"""Two-sided limit: correctors only lean against the error (x e>=0). rms(e) <= rms(W)/(1-R), R=sup_w Re[b Ghat + kap iw Khat].
One rate: R = max_v [ n p/(p+v) + q v/(1+v) ], p=(aM)^2. Then cycles, then kinds."""
import numpy as np
r=np.random.default_rng(5)
def R(n,q,aM):
    p=aM*aM;v=np.concatenate([[0],np.logspace(-6,8,4001)]);return max(q,(n*p/(p+v)+q*v/(1+v)).max())
ok=lambda n,q,aM:(aM*aM*(q+n-1)-1)<2*np.sqrt(aM*aM*(1-q)*(1-n))
bad=0
for _ in range(20000):
    n,q=r.uniform(0,1,2);aM=10**r.uniform(-1.5,1.5);x=R(n,q,aM);bad+=(x<1-1e-6)!=ok(n,q,aM) and abs(x-1)>1e-4
    if aM<=1:assert abs(x-max(n,q))<1e-6
    assert x<=n+q+1e-9
print('closed form of R<1 against the maximum: %d disagreements of 20000'%bad)
h=.01;T=8000;w=-9;c=0
for k in range(150):
    n,q=r.uniform(.05,.95,2);a=r.uniform(.1,1.5);M=r.uniform(.3,8);rr=R(n,q,a*M)
    if rr>.98:continue
    c+=1;b=n*a;F=H=f=y=0.;E=W=0.;tm=1.;j=r.normal(0,.3);V=r.uniform(0,.3);wk=-9;per=r.uniform(.5,20)
    for i in range(T):
        room=(F+q*H)/(1-q);mode=k%4
        th=1 if mode==0 else (np.sin(i*h*6.28/per)>0)*1. if mode==1 else (1. if room>0 else .3) if mode==2 else r.random()
        e=room*th;w0=f+q*y                       # W: outsiders' push and followers' answer to news alone
        E+=e*e;W+=w0*w0
        if i>200:wk=max(wk,(E/W)**.5*(1-rr))
        dN=V*h**.5*r.normal();out=j*np.sin(i*h*.7)
        F+=h*(-a*F+b*e+out);H+=-h*(H+e)/M+dN;f+=h*(-a*f+out);y+=-h*y/M+dN
    w=max(w,wk)
print('two sides: %d markets, largest rms(e)(1-R)/rms(W) = %.3f (limit 1)'%(c,w))
print('\ncycles: a=1, q=.5, M=10, border without correctors n=%.2f; R at n=.4,.5,.55,.6,.7: '%(1-.5+.1),' '.join('%.3f'%R(n,.5,10) for n in(.4,.5,.55,.6,.7)))
for low in(1.,.5,0.):
    F,H=.2,0.;es=[]
    for i in range(40000):
        e=(F+.5*H)/.5
        if e<0:e*=low
        es.append(e);F+=h*(-F+.7*e*max(0,1-(F/1.)**2 if F*e>0 else 1));H+=-h*(H+e)/10
    es=np.array(es[20000:]);sg=(es>1e-3)*1;ups=((sg[1:]>sg[:-1])).sum()
    print('n=.7, part of a low price left %.1f: too high %.0f%% of the time, mean error %+.3f, largest %.2f, returns %d times in 200 years'%(low,100*sg.mean(),es.mean(),es.max(),ups))
print('\nkinds: L e'"'"'-looking correctors: e''=(d+L)e-LF, F''=be-aF')
def fate(a,b,d,L):
    ev=np.linalg.eigvals([[d+L,-L],[b,-a]]);s=(ev.real<-1e-9).sum();return ['lasts','dies','either'][s]
b_=0
for _ in range(20000):
    a,d,L=r.uniform(.02,1),r.uniform(0,.1),10**r.uniform(-2,1);b=a*r.uniform(.3,3);z=fate(a,b,d,L);bor=a*(1+d/L)
    if abs(b-bor)<1e-4 or abs(L+d-a)<1e-4:continue
    want='dies' if b<bor else ('lasts' if L+d>a else 'either');b_+=z!=want
print('fate against the rule: %d disagreements of 20000'%b_)
a,d,Ls,rho=.05,.04,.1,.25
for N in(1,5,20,100):
    Lc=Ls*(1+N*rho);print('N=%3d: border b/a single difference %.2f, kind %.2f'%(N,1+d/Ls,1+d/Lc),'| at b/a=1.2: single %s, kind %s'%(fate(a,1.2*a,d,Ls),fate(a,1.2*a,d,Lc)))
