"""(a-b)*area(e) <= 1+(aM-1)F(t)+aM(q-1)^+ e(t) at every date, for dF = -aF + (at most b)e, any correctors, price bounded by cap. No news."""
import numpy as np
r=np.random.default_rng(9);h=.005;w=-9;n=0;again=0;brk=0;life=[];late=0
for k in range(300):
    a=r.uniform(.05,2);b=a*r.uniform(0,.98);q=r.uniform(.1,.95) if k%2 else r.uniform(1.05,2);M=r.uniform(.3,8);cap=r.uniform(3,30);Fm=r.uniform(1,20)
    F=1.;H=0.;A=0.;e=0.;c=r.uniform(0,.8)*(k%3>0);T=0;broken=False;rm=0.
    for i in range(int(80/h)):
        room=F+q*H                      # e=(room-x)/(1-q) for q<1; for q>=1: e<=room+q e, x=room+(q-1)e>=0
        if q<1: e=min(max(0,room/(1-q))*(1-c*(np.sin(i*h)>0)),cap)
        else:
            e=min(max(e,.5)*(1+h*r.uniform(0,2)),cap)       # some growing course
            if room+(q-1)*e<0: e=0.
        if room+(q-1)*e< -1e-12: broken=True
        if broken:
            if q<1: again=max(again,e); F+=h*(-a*F+b*e);H+=-h*(H+e)/M; continue
            break
        bound=1+(a*M-1)*F+a*M*max(q-1,0)*e
        w=max(w,((a-b)*A-bound)/(1+abs(bound)));n+=1
        A+=e*h;F+=h*(-a*F+b*e*max(0,1-F/Fm));H+=-h*(H+e)/M     # believers run out at Fm
        if e>.05:T=i*h
    brk+=broken;late+=T>79
print('q<1: largest error after the end %.1e'%again);print('%d dates; largest (left-right)/(1+|right|) %.1e; courses that end: %d; still above 0.05 after 79 years: %d'%(n,w,brk,late))
bs=lambda a,q,M:a if a*q*M<=1 else a-(np.sqrt(q*(a*M-1))-np.sqrt(1-q))**2/M
for a,q,M in[(.1,.8,2),(.5,.8,2),(1,.8,2),(2,.8,2),(1,.5,10),(.1,.6,20)]:print('a %.2f q %.1f M %4.1f border b*/a %.2f, safe side (1-q) %.2f'%(a,q,M,bs(a,q,M)/a,1-q))
