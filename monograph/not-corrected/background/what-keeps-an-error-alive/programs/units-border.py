"""Check of the section on new units. F' = -aF + b e (1-F/Fm); units built from orders s e, arriving L late, wearing out at w;
0 <= e <= F + q S - lam U with correctors that come and go; S' = -S/M + e'. lam=1, k=s. All inputs invented."""
import random
from math import sqrt
random.seed(3)
def sim(a,b,k,w,q=0.,M=1.,L=0.,Fm=20.,corr=False,T=150.,dt=.01,track=False):
    F=1.;H=0.;U=0.;n=int(L/dt);old=[0.]*(n+1);area=0.;c=0.;worst=1e9;j=0;t=0.;top=0.
    lo=k/w
    while t<T:
        Z=F-U+q*H                      # e = Z + q e -> e = Z/(1-q), S = H + e
        e=Z/(1-q)
        if e<=0 and t>0: return t,area,worst,top
        if corr:
            if random.random()<dt: c=random.random()*.7
            e*=1-c
        top=max(top,e)
        if top>1e6: return None,area,worst,top
        # right side of the limit
        O_=sum(old)*dt if track else 0
        if track and j%200==0:
            rs=1-F+a/w*(U+k*O_)-a*q*M*H
            worst=min(worst,rs-(a*(1+lo)-b)*area)
        F+=(-a*F+b*e*(1-F/Fm))*dt; area+=e*dt
        late=old[j%(n+1)] if n else e
        old[j%(n+1)]=e
        U+=(k*late-w*U)*dt; H+=-(H+e)/M*dt; j+=1;t+=dt
    return None,area,worst,top
bad=0;m=1e9;cnt=0
for i in range(60):
    a=random.uniform(.2,1);w=random.uniform(.05,.6);k=random.uniform(.05,1.5);q=random.choice([0,random.uniform(0,.8)])
    b=a*(1+k/w)*random.uniform(.2,.95);M=random.uniform(.3,3);L=random.choice([0,random.uniform(0,4)])
    r=sim(a,b,k,w,q,M,L,corr=random.random()<.6,track=True,T=80); m=min(m,r[2]); cnt+=1
print(cnt,'markets below b/a = 1+k/w: least room left in the limit on the area %.4f (never below 0 = holds)'%m)
print('straight line, no pool: border against (root k + root(a-w))^2 or a(1+k/w)')
def lin(a,b,k,w):
    return sim(a,b,k,w,Fm=1e12,T=300,dt=.01)
for a,k,w in((.5,.3,.02),(.5,.3,.1),(.5,.3,.3),(.5,.3,.8)):
    B=(sqrt(k)+sqrt(a-w))**2 if w<a and w*w<k*(a-w) else a*(1+k/w)
    out=[]
    for f in(.93,1.07):
        t,ar,_,top=lin(a,B*f,k,w); out.append('%s'%('ends or fades' if (t or top<1e3) else 'grows'))
    print('  w=%.2f border b/a=%.2f, 1+k/w=%.2f:'%(w,B/a,1+k/w),out)
print('limited pool, a=.5 k=.3 w=.1 (1+k/w = 4): end, top; Fm=20')
for n in(2.5,3.5,3.9,4.5,6):
    for L in(0,3):
        t,ar,_,top=sim(.5,.5*n,.3,.1,L=L,T=300); print('  successors',n,'delay',L,'ends at',None if t is None else round(t,1),'top %.1f'%top)
print('limited pool: least number of successors (steps of 5 per cent) at which the error still stands after 300 years, against 1+k/w')
for a,k,w in((.5,.3,.1),(.5,.3,.3),(.5,.3,.8),(.2,.1,.2)):
    row=[]
    for L in(0,1,3):
        n=1+k/w; 
        while n<200 and sim(a,a*n*1.02,k,w,L=L,T=300,dt=.02)[0] is not None: n*=1.05
        row.append('%.1f'%n if n<200 else 'none')
    print('  a=%.1f k=%.1f w=%.1f: 1+k/w=%.2f; delay 0, 1, 3 years:'%(a,k,w,1+k/w),row)
