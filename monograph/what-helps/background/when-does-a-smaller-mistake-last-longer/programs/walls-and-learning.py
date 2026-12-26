"""Own checks for walls, one curve for all loan rules, big steps, learning."""
import math, random
s2=.01
def w(d): return -.5+math.sqrt(.25+2*d/s2)
def life(b,d): return 2*math.log(1/b)/s2 if d==0 else (1-b**w(d))/d
def lifeup(b): return 2*(math.log(1/b)-(1-b))/s2
def top(f,lo,hi,n=200000):
    return max((f(lo+(hi-lo)*i/n),lo+(hi-lo)*i/n) for i in range(1,n))
print("A. own money y: loan b with the largest sum e x life, no sure end; by hand ln(1/b)=1-(1-y)/b")
for y in(.75,.8,.9,1.0):
    c=1-y; m,b=top(lambda b:(b-c)*life(b,0),c,1,20000); mu,bu=top(lambda b:(b-c)*lifeup(b),c,1,20000)
    print(f"  y {y}: fixed b {b:.4f} (rest of the hand rule {math.log(1/b)-1+c/b:+.4f}) = price limit {b/(b+y):.4f}, sum {m:.1f}; topped up b {bu:.4f} = price limit {bu/(bu+y):.4f}")
print("B. near the wall, with a pause too: mean error e T/(T+R) at price limits, y .75")
for d,R in((0,5),(.05,5),(.5,1),(5,.2)):
    r=[]
    for L in(.45,.50,.54,.56,.57):
        b=L*.75/(1-L); e=b-.25; T=life(b,d); r.append(e*T/(T+R))
    print(f"  sure end {d}, pause {R}:"," ".join(f"{x:.3f}" for x in r))
print("C. big step: any error below d x (sum now) has a smaller sum")
for L,d in((.55,.05),(.50,.05),(.55,.2),(.45,.05)):
    b=L*.75/(1-L);e=b-.25;S=e*life(b,d);e1=d*S; b1=e1+.25
    lo,hi=0,e
    print(f"  L {L} d {d}: error {e:.3f} sum {S:.2f}; safe below {e1:.3f}, sum there {e1*life(b1,d):.2f}")
print("D. learning from a noisy price: evidence grows like e^2, ends at B. Least sure end x life without it")
def S(e,d,B): 
    mu=e*e/2; th=-.5+math.sqrt(.25+d/mu); return e*(1-math.exp(-B*th))/d
for B in(1,3,10,100):
    lo,hi=1e-4,100.
    for _ in range(80):
        d=(lo*hi)**.5
        if S(1.0001,d,B)>S(.9999,d,B): hi=d
        else: lo=d
    print(f"  B {B}: d x T0 = {hi*2*B:.3f}")
random.seed(3)
def simT(e,B,dt=.02,n=1500):
    tot=0
    for _ in range(n):
        x=t=0.
        while x<B: x+=e*e/2*dt+e*math.sqrt(dt)*random.gauss(0,1); t+=dt
        tot+=t
    return tot/n
for e in(1.,1.4): print(f"  drawn: e {e} life {simT(e,3):.2f}, formula {6/e/e:.2f}")
