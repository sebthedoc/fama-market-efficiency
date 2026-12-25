"""How fast can an error fall without news? e = F + qS - B - x, dS = -S/M dt + de, F' >= -a F, q < 1.
B = what extra units take off, x = what correctors and forced sellers take off.
1. years needed at least for a fall of the share d after a quiet plateau: -ln(1-d(1-q))/a
2. the q needed for a fall of d in the time tau
3. random paths against the exact limit; how much is back after a fast sale that ends"""
from math import log,exp
import random
print("years at least for a fall by the share d of the error, quiet plateau before, no units, sellers or correctors")
print("belief kept, years | q | d=0.2 0.5 0.9")
for y in (13.4,3,1,.25):
    for q in (0,.5,.8,.95):
        print(y,q,*[f"{-log(1-d*(1-q))*y:.3f}" for d in(.2,.5,.9)])
print("least q for a fall by d within tau trading days (250 a year); belief kept y years")
for y in(13.4,1,.25):
    for days in(1,20): print(y,days,*[f"d={d}: {max(0,1-(1-exp(-days/250/y))/d):.4f}" for d in(.05,.2,.5)])
random.seed(1); worst=-9
for k in range(400):
    q=random.uniform(0,.95);M=random.choice([.3,1,3,10]);a=random.choice([.07,.3,1]);h=a*random.random()
    n=2000;dt=.005;F=1.;S=0.;B=x=0.;e=1.;path=[(e,F,S,B,x,0.)];I=0.;tg=random.uniform(0,1)
    for i in range(n):
        F2=F+dt*(-a*F+h*random.choice([0,0,1.5*max(e,0)]))
        if random.random()<.01: tg=random.uniform(0,1)
        x2=x+(tg-x)*dt*5; B2=max(0,B+dt*random.choice([.3*max(e,0),-.05*B]))
        de=((F2-F)-q*S/M*dt-(B2-B)-(x2-x))/(1-q)
        I+=max(S,0)/M*dt; S+=-S/M*dt+de; e+=de;F,B,x=F2,B2,x2; path.append((e,F,S,B,x,I))
    for _ in range(300):
        i,j=sorted(random.sample(range(n+1),2)); p,r=path[i],path[j]
        lim=((1-(1-a*dt)**(j-i))*p[1]+q*(r[5]-p[5])+r[3]-p[3]+r[4]-p[4])/(1-q)
        worst=max(worst,p[0]-r[0]-lim)
print("largest excess of fall over the limit in 120,000 pairs of dates:",f"{worst:.1e}")
print("a sale of 0.3 within 2 weeks that ends after another 2 weeks; newcomers w=1, stay 25 y, half learnt in 20 y")
a=1/25+log(2)/20
for q in(0,.5,.8):
  for M in(.25,2):
    dt=.0005;F=1.;S=0.;e=1.;x=0.;low=1.;out=[]
    for i in range(int(5/dt)):
        t=i*dt; x2=.3*min(1,(t+dt)*26) if t<2/26 else max(0,.3*(1-(t+dt-2/26)*26))
        F2=F+dt*(-a*F+e/25); de=(F2-F-q*S/M*dt-(x2-x))/(1-q); S+=-S/M*dt+de; e+=de; F,x=F2,x2; low=min(low,e)
        for T in(.25,1,4.99):
            if abs(t-T)<dt/2: out.append(f"{T}: {e:.2f} (F {F:.2f})")
    print("q",q,"M",M,"low",f"{low:.2f}",*out)
