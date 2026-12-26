"""Figures of 'Are the losers the same people?'. Standard library only. Parts 1 to 5 use invented figures; part 6 is arithmetic on printed ones."""
import math, random
random.seed(11)

print("1. Who bears this year's bill (Proposition 2.1): formula / a crowd drawn at random; money older than Y in brackets")
def old(q,l,Y): return math.exp(-q*Y)*(1+q/l*(1-math.exp(-l*Y)))
def drawn(q,l,Y,n=200000):
    a=b=0.
    for _ in range(n):
        t=random.expovariate(q); m=(1-math.exp(-l*t))/l   # in a steady flow the time since entry is exponential
        a+=m; b+=m*(t>Y)
    return b/a
for q in (.05,.30,.80):
    print("   quit %2.0f%% a year: "%(100*q)+"   ".join("bill %3.0f%%: %.2f/%.2f (%.2f)"%(100*l,old(q,l,5),drawn(q,l,5),math.exp(-(l+q)*5)) for l in (.01,.5,2.)))

print("2. Years until the money in the mistake is halved: no new persons / no new money from anybody")
def half(q,l,persons):
    # stake at time t after the stop, as a part of the first stake 1/(q(q+l))
    def f(t):
        if not persons: return math.exp(-(q+l)*t)
        # sum over persons there at the stop: exp(-q t)[m0 e^{-lt} + (1-e^{-lt})/l], mean of m0 over persons is 1/(q+l)
        return math.exp(-q*t)*(math.exp(-l*t)+(q+l)/l*(1-math.exp(-l*t)))
    lo,hi=0.,2000.
    for _ in range(100):
        m=(lo+hi)/2
        if f(m)>.5: lo=m
        else: hi=m
    return lo
for q in (.05,.30):
    for l in (.01,1.): print("   quit %2.0f%%, bill %3.0f%%: %.1f / %.1f"%(100*q,100*l,half(q,l,True),half(q,l,False)))

print("3. Least part that stays (Theorem 3.1): books of random markets, kept in money, units and shares of the whole")
def run(d,c,n,D,s1,f,s0,keep,m0,dt=.25,T=150,r=.05):
    W=1.; s=s0; e=f*s; v=1.; N=m0/(1+e); x=s/((1+e)*v); S=1-N*(1+e)*v; low=9.; t=0
    cost=(max(d,n) if keep else d)+c; b=s1*D/(D+cost); simple=s1*D/(D+d+c)
    if x>N or S<0: return None
    while t<T:
        P=1+e; W=N*P*v+S; dN=n*N*dt
        spend=x*d*v*dt+s1*D*W*dt-c*e*x*v*dt
        v1=v*(1+(r-d)*dt); N1=N+dN
        S1=S*(1+r*dt)+(N-x)*d*v*dt+(1-s1)*D*W*dt-(1. if keep else P)*v*dN+spend
        lo,hi=0.,f
        for _ in range(45):
            q=(lo+hi)/2; A=(x+spend/((1+q)*v1))*(1+q)*v1; share=A/(N1*(1+q)*v1+S1)
            if f*share>q: lo=q
            else: hi=q
        e=lo; x+=spend/((1+e)*v1); N,v,S=N1,v1,S1; t+=dt
        if x>N or S<0: break
        low=min(low,x*(1+e)*v/(N*(1+e)*v+S))
    return low/b,low/simple,t
for keep in (0,1):
    out=[]
    while len(out)<80:
        d,c,n=[random.uniform(0,.05) for _ in range(3)]; D=random.uniform(.003,.053); s1=random.uniform(.05,.6)
        b=D/(D+(max(d,n) if keep else d)+c)*s1
        o=run(d,c,n,D,s1,random.uniform(.2,4),b*1.0001,keep,random.uniform(.65,.95))
        if o: out.append(o)
    print("   makers of new units %-17s 80 markets: least share / its bound %.4f; below s1 D/(D+d+c): %d; mean years followed %.0f"%("keep the gain:" if keep else "gain nothing:",min(o[0] for o in out),sum(o[1]<.9999 for o in out),sum(o[2] for o in out)/80))

print("4. No new savings at all: a steady error after ten years, mistaken own every unit and a fifth of all money")
def ten(e0,d,s=.2,h=.001):
    f=e0/s
    for _ in range(int(10/h)):
        e=f*s; s-=h*s*d*e*(1-s)/(1+e*s)     # equation (1) with D=c=n=0 and x=N
    return f*s
for e0 in (.5,2.): print("   from %3.0f%%: "%(100*e0)+", ".join("payout %g%%: %.1f%%"%(100*d,100*ten(e0,d)) for d in (.01,.02,.04)))
D,l=.005,.01; print("   savings 0.5%% of all money a year, bill 1%%: part that stays %.2f, half of the way in %.0f years"%(D/(D+l),math.log(2)/(D+l)))

print("5. Closed paths (Propositions 4.1 and 4.2)")
n=20000
def wave(scale):
    a=[(random.gauss(0,1)/m,random.gauss(0,1)/m) for m in range(1,6)]
    return [scale*sum(p*math.sin(2*math.pi*m*k/n)+q*math.cos(2*math.pi*m*k/n) for m,(p,q) in enumerate(a,1)) for k in range(n)]
def loss(x,e): return -sum((x[k]+x[(k+1)%n])/2*(e[(k+1)%n]-e[k]) for k in range(n))
g=lambda z:.4*math.sinh(z)
X=wave(.3); Y=wave(.2); print("   crowd alone: %.5f; with others: crowd loses %.5f, others gain %.5f"%(loss(X,[g(a) for a in X]),loss(X,[g(a+b) for a,b in zip(X,Y)]),-loss(Y,[g(a+b) for a,b in zip(X,Y)])))
P=[wave(.05) for _ in range(100)]; e=[g(sum(p[k] for p in P)) for k in range(n)]; L=[loss(p,e) for p in P]
print("   100 persons alone in the market: together %.5f, the losers among them %.4f"%(sum(L),sum(z for z in L if z>0)))
a,beta,T=2.,1.5,20.; X=wave(.1); dX=[(X[(k+1)%n]-X[k-1])/(2*T/n) for k in range(n)]; e=[(x+y/a)/beta for x,y in zip(X,dX)]
print("   follower: loss %.5f, formula %.5f"%(loss(X,e),sum(y*y for y in dX)*T/n/(a*beta)))

print("6. Sums on printed figures (India, year to March 2026; Indian saving)")
for name,p,z,lo,hi in (("under 5",31.86,32696,0,5),("5 to 10",8.36,15540,5,10),("10 to 25",2.47,8470,10,25),("25 to 50",.62,3703,25,50)):
    x=z*1e7/(p*1e5)/1e5; print("   income %-8s lakh: %.0f%% of traders, loss %.2f lakh each, %s"%(name,100*p/43.54,x,("%.1f to %.1f%%"%(100*x/hi,100*x/lo)) if lo else "at least %.1f%%"%(100*x/hi)))
print("   not new: %.0f%% of the net loss; lost in each of five years: %.1f%% of persons, %.0f%% of the net loss"%(100*80290/91685,100*8.69/167,100*8.69*13.79e10/3.85e12))
print("   entrants still trading, 1 and 10 years: 44.1 and 27.0, a yearly %.1f%% between; from 2 years on %.1f%%"%(100*math.log(44.1/27)/9,100*math.log(37.4/27)/8))
print("   saving 2024-25: %.1f and %.1f%% of GDP"%(100*6900602/31807309,100*(3828361-1571242)/31807309))
print("   Nasdaq: a third of the whole gap of 5.4 points is %.1f; New York: a third of 1.26 is %.2f"%(5.4/3,1.26/3))
print("   costs in the net loss, year to March 2026: %.0f%%"%(100*25/(72+25)))
print("   Taiwan: 4.7 and 3.6%% a month are %.0f and %.0f%% in twelve months"%(100*(1-.953**12),100*(1-.964**12)))
