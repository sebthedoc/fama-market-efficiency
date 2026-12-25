"""Two markets with the same pricing rule. Value V: random walk, variance s^2 a year. Orders dy.
KNOWN: somebody trades b(V-P)dt beside chance orders z (sd 1 a year). NOBODY: chance orders only. Takers price as if KNOWN in both.
Filter from a showing (gap variance 0): S' = s^2 - b^2 S^2, so S = (s/b) tanh(s b t), price step = b S dy. (sd of z = 1)
Prints for both: yearly movement of the price, way back, autocorrelation of orders and of price steps, gap by age. Then the pay of one who knows that nobody knows."""
import numpy as np
rng=np.random.default_rng(3); s=.3; b=3.; m=250; N=4000; Y=10; n=m*Y; dt=1/m
t=np.arange(n)*dt; lam=s*np.tanh(s*b*(t+dt/2))
def run(known,b=b):
    V=np.zeros(N);P=np.zeros(N);dP=np.empty((n,N));dy_=np.empty((n,N));gap={}
    for i in range(n):
        dy=rng.standard_normal(N)*dt**.5+(b*(V-P)*dt if known else 0)
        d=lam[i]*dy; P=P+d; V=V+s*dt**.5*rng.standard_normal(N); dP[i]=d;dy_[i]=dy
        if (i+1)%m==0 and (i+1)//m in(1,3,5,10): gap[(i+1)//m]=((V-P)**2).mean()**.5
    # work after year 3, when lam is nearly constant
    k=3*m; x=dP[k:]; mv=x.std()*m**.5
    ac=lambda z,l:(z[:-l]*z[l:]).mean()/(z*z).mean()
    c=np.cumsum(dP,0)
    def back(h):  # monthly move, then h months: part back
        M=21; st=np.arange(k,n-(h+1)*M,M); a=c[st+M]-c[st]; f=c[st+(h+1)*M]-c[st+M]; return -(a*f).sum()/(a*a).sum()
    return mv,[round(ac(dy_[k:],l),4) for l in(1,5,21)],[round(ac(x,l),4) for l in(1,5,21)],[round(back(h),3) for h in(1,12,36)],{a:round(g,3) for a,g in gap.items()},round((dy_[k:]**2).mean()/dt,4)
for nm,kn in(("somebody knows",1),("nobody knows",0)):
    r=run(kn); print(nm,"| movement",round(r[0],4),"| orders corr",r[1],"| price corr",r[2],"| back 1,12,36 months",r[3],"| gap V-P at 1,3,5,10 y",r[4],"| order var",r[5])
print("gap expected: known",[round((s/b*np.tanh(s*b*a))**.5,3) for a in(1,3,5,10)],"nobody, long run",[round(s*(2*a)**.5,3) for a in(1,3,5,10)])
print("Pay of one who knows that nobody knows, shown with chance 1/T a year; yearly gain/sd, holding -P scaled by the best weight; lam=s")
for T in(1,2,5,10,20,50):
    a=rng.exponential(T,400000); e=s*np.sqrt(a)*rng.standard_normal(400000)   # price minus last shown value
    mu=e/T; var=s*s+(e*e+s*s*a)/T          # price noise each year + jump at the showing to the new value
    print(T,"typical error",round((e**2).mean()**.5,2),"best yearly Sharpe",round((mu*mu/var).mean()**.5,3))
