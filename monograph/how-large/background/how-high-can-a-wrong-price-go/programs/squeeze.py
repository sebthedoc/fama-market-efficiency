# Bettors whose money shrinks while the price rises: a book of trades, and the formula beside it.
# V=1, old holders p = 1 + n - x (n units of believers, x sold short). Believers pay in dm steps.
# Bettors enter at p0 with money w0 and hold L units for each unit of money; they follow with a short delay.
import math
def book(m,w0,L,p0,steps=60000,delay=20,wait=3000):
    n=x=0.; w=w0; p=1.; cB=cO=cW=0.; on=False; peak=1.
    for j in range(steps+wait):
        dm=m/steps if j<steps else 0.
        if dm: n+=dm/p; cB-=dm; cO+=dm
        tgt=L*max(w,0) if on else 0.
        if w<=0: dx=-x
        elif not on and p>=p0: on=True; dx=0.
        elif on and (x<tgt and not hasattr(book,'f')) : # sells only while price is at or above p0
            dx=min((tgt-x)/delay, max(0,1+n-x-p0))
        else: dx=(tgt-x)/delay
        pn=1+n-(x+dx); q=.5*(p+pn)            # trade at the mean price of the step
        cW+=dx*q; cO-=dx*q; x+=dx; p=pn; w=w0+cW-p*x; peak=max(peak,p)
    assert abs(cB+cO+cW)<1e-9
    return p,peak,w,x
def M(p,w0,L,p0): return (p*p-1)/2-(w0*(1-(1+L*p)*math.exp(-L*(p-p0))) if p>=p0 else 0)
def formula(m,w0,L,p0):
    p=1.
    if m<=(p0*p0-1)/2+L*w0*p0: return min(p0,math.sqrt(1+2*m))
    p=p0
    while M(p,w0,L,p0)<m: p+=1e-4
    return p
def cross(L,p0):
    lo,hi=p0,60.
    for _ in range(80):
        q=.5*(lo+hi)
        if math.exp(L*(q-p0))<1+L*q: lo=q
        else: hi=q
    return lo
if __name__=="__main__":
    p0=.04/.035
    print("price from which the bettors have raised it, by L:",{L:round(cross(L,p0),2) for L in (.5,1,2,3,5)})
    print(f"{'m':>5}{'w0':>6}{'L':>4} | no bettors | book  formula | bettors' money left | bound sqrt(1+2(m+w0))")
    for m,w0,L in ((.5,.1,1),(.5,.3,1),(2,.3,1),(4,.3,1),(4,.8,1),(1,.3,3),(2,.3,3),(.8,.1,5),(1.2,.1,5),(2,.1,5),(2,.4,3)):
        p,pk,w,x=book(m,w0,L,p0)
        print(f"{m:5}{w0:6}{L:4} | {math.sqrt(1+2*m):9.3f}  | {p:.3f} {formula(m,w0,L,p0):.3f}  | {w:8.4f}  | {math.sqrt(1+2*(m+w0)):.3f}")
