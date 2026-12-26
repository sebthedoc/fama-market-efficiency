"""All computed figures of 'Which wrong prices can be found out, and which cannot'. Invented numbers, no data. Needs numpy.
python3 which_wrong.py"""
import math
import numpy as np
z=1.6448536; d=.04; s=.10
Phi=lambda x:.5*math.erfc(-x/2**.5)
def root(f,a,b):
    up=f(b)>0
    for _ in range(80):
        m=(a+b)/2
        if (f(m)>0)==up: b=m
        else: a=m
    return (a+b)/2
A=lambda k,h:h if abs(k*h)<1e-10 else -math.expm1(-k*h)/k
def delta(M,h): return root(lambda x:A(d-x,h)-M*A(d,h),0,60/h+1)
wait=lambda dl,s=s:(z*s/dl)**2
T1=wait(d/2)
print("Table 1, price twice the value")
print("  pays for ever, alone: %.1f; payout yield 2 per cent: %.1f"%(T1,wait(.01)))
print("  one named among 20, c=.8: %.1f; return known: %.1f"%(T1*.2*(1+1/19),T1*.2*(1+19*.8)/(1+18*.8)))
print("  10 of 20: %.1f; 19 of 20: %.1f"%(T1*.2*.2,T1*.2*(1/19+1)))
print("  20 dear alike, c=.2, return known: %.1f"%(T1*(.2+.8/20)))
print("  the two correlations exchanged: %.1f and %.1f"%(T1*.8*(1+1/19),T1*(.8+.2/20)))
print("  two things, usual yields 3 and 5 per cent, c=.8: %.1f"%(z*z*s*s*.2*2/(.025-.015)**2))
print("  value paid at a random time, 1 in 10 a year: %.1f"%wait((d+.1)/2))
print("  outside knowledge: error .2 from %.2f, error .5 from %.2f times the value"%(math.exp(.2*z),math.exp(.5*z)))
print("Table 2, greatest price that stands unrefuted; years left 1, 5, 10, 30, 60, for ever")
for t in (5,10,30,100):
    x=z*s/t**.5; print("  record %3d: "%t+" ".join("%.2f"%(A(d-x,h)/A(d,h)) for h in (1,5,10,30,60)),"any" if x>=d else "%.2f"%(1/(1-x/d)))
print("life of 30 years: mistake that stands still; claim about the first day")
for M in (2,1.2,1.1): print("  M=%.1f: %.1f; %.1f"%(M,root(lambda t:delta(M,30-t)*t**.5-z*s,1e-6,30-1e-4),wait(delta(M,30))))
R=np.random.default_rng(5); N=20
print("one dear among 20, nobody says which (c=.8), draws")
e=R.standard_normal((300000,N)); g=(e-e.mean(1,keepdims=True))
cm=np.quantile(g.max(1)/math.sqrt(.95),.95); ca=np.quantile((g**2).sum(1),.95)
def pw(k,any_):                      # k = shift of the named contrast in units of its spread
    mu=np.full(N,-1/N); mu[0]+=1; mu*=k/math.sqrt(.95)
    q=g+mu; return np.mean((q**2).sum(1)>ca) if any_ else np.mean(q.max(1)/math.sqrt(.95)>cm)
w=T1*.2*(1+1/19)
for name,a in (("largest gap",0),("any gap",1)): print("  %s: %.0f years"%(name,w*(root(lambda k:pw(k,a)-.5,1,6)/z)**2))
# check of Theorem 3.1 by draws: unknown return, different usual yields, the suspected thing named
def draw(T,wrong,n=60000):
    rr=R.uniform(.07,.12,(n,1)); D=np.c_[np.full(n,.04),R.uniform(.02,.06,(n,N-1))]; y=D.copy(); y[:,0]/=2
    gr=rr-(D if wrong else y); u=R.standard_normal((n,1)); v=R.standard_normal((n,N))
    x=(gr+y)*T+s*T**.5*(math.sqrt(.8)*u+math.sqrt(.2)*v)      # growth less what the price needs, up to the return
    c=(x[:,1:].mean(1)-x[:,0])/(s*math.sqrt(T*.2*(1+1/(N-1)))); return np.mean(c>z)
print("  check, thing named, usual yields different: false alarm %.3f, chance %.3f"%(draw(w,0),draw(w,1)))
def draw1(M,wrong,n=200000):
    T=wait(d*(1-1/M)); r=.07; need=r-d/M; mg=r-d if wrong else need
    return np.mean((mg-need)*T+s*T**.5*R.standard_normal(n)<-z*s*T**.5)
print("check of Proposition 1.1 at 2 and 10 times the value: "+"; ".join("false alarm %.3f, chance %.3f"%(draw1(M,0),draw1(M,1)) for M in (2,10)))
print("payouts that return to a path at the rate k; claim about the first day; level and slope may both be claimed")
uu=(np.arange(8000)+.5)/8000
def slopes(k,M):
    out=[]
    for m in np.r_[np.linspace(-6,-2,41)[:-1],np.linspace(-2,math.log(M)-1e-3,140)]:
        f=lambda x:np.mean(np.exp(m*(1-uu**(k/(d-x)))))/(d-x)-M/d
        if f(-5.)<0<f(d-1e-6):
            a,b=-5.,d-1e-6
            for _ in range(45):
                c=(a+b)/2
                if f(c)>0: b=c
                else: a=c
            out.append((m,(a+b)/2))
    return np.array(out)
G=R.standard_normal((40000,2))
for k,Ms in ((.2,(2,)),(.5,(2,)),(.05,(2,10))):
    for M in Ms:
        C=slopes(k,M); F=np.c_[k*C[:,0]+C[:,1],C[:,1]*k]/s
        H=lambda T:np.array([[T,T*T/2],[T*T/2,T**3/3]])
        lo=root(lambda T:np.einsum('ij,jk,ik->i',F,H(T),F).min()-z*z,.05,500)
        def power(T):                # rejects only if every mix is rejected by its own test
            V=F@np.linalg.cholesky(H(T)); n=np.sqrt((V**2).sum(1)); return np.mean(np.all(G@V.T/n<n-z,axis=1))
        a,b=lo*.95,lo*1.5
        for _ in range(12):
            m=(a+b)/2
            if power(m)>.5: b=m
            else: a=m
        print("  k=%.2f M=%d: no test before %.1f; a test that has it after %.1f"%(k,M,lo,(a+b)/2))
