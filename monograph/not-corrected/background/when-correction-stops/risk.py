"""Numbers of the sections on risk and on the border (sections 7 and 8). Units as printed. Runs in seconds."""
from math import sqrt,isclose
import random
def bis(f,a,b,n=200):
    s=f(a)>0
    for _ in range(n):
        m=(a+b)/2
        if (f(m)>0)==s: a=m
        else: b=m
    return (a+b)/2
Rf=lambda r: sqrt((1-r)/(1+r))/r*(2+r+sqrt(2-r*r))      # risk number, positions paid at the value
P=lambda r: (1-r-r*r+sqrt(2-r*r))/(1+r)                 # pay times g/nu, same case
v_of=lambda r:(1-r)/r                                   # error in units Sigma/nu
rR=lambda x: bis(lambda r:Rf(r)-x,1e-12,1-1e-15)
W=lambda v: v/((1+v)*(2+v))                             # pay times g/nu, value never shown
print("A. one asset, aversion 3, swing 30 per cent, noise .3 of wealth; error in per cent: first order, exact")
for years in (1,2,4):
    nu=1/years; x=3*.3*.3/nu; u=.09/nu
    print(f"  paid out in {years} y: R={x:.2f}  {100*sqrt(x*x/8*u):.1f}  {100*sqrt(v_of(rR(x))*u):.1f}")
print("B. error over Sigma/nu, exact; over first order; with the risk charged moment by moment")
for x in (.1,.3,.5,1,2,3):
    r=rR(x); vl=bis(lambda v:v*(2+v)**3/(1+v)**2-x*x,0,50)
    print(f"  R={x}: {v_of(r):.4f}  {v_of(r)/(x*x/8):.3f}  local {vl:.4f}")
print("C. free entry, paid at the value: exact error over g chi Sigma/(2 nu^2)")
for c in (.01,.03,.06,.12,.24,.5,1,2):
    r=bis(lambda r:P(r)-c,0,1-1e-15); print(f"  g chi/nu={c}: v={v_of(r):.4f} ratio {v_of(r)/(c/2):.3f}")
print("D. ten portfolios, swing 20 per cent each, noise times news 100 and nine times 1, aversion 3, bill .01, nu=1")
def budget(lam,c,nu=None):
    nu=nu or [1]*len(lam)
    tot=lambda G:sum(n*P(rR(G*sqrt(l)/n)) for l,n in zip(lam,nu))-c
    G=bis(tot,1e-9,1e4,80); return G,[v_of(rR(G*sqrt(l)/n)) for l,n in zip(lam,nu)]
for lam in ([100]+[1]*9,[200]+[1]*9,[1]*10):
    G,vs=budget(lam,.03)
    fo=[.015*l/sum(lam) for l in lam]
    print(f"  first noise {lam[0]}: exact {100*sqrt(.04*vs[0]):.2f} and {100*sqrt(.04*vs[1]):.2f}; first order {100*sqrt(.04*fo[0]):.2f} and {100*sqrt(.04*fo[1]):.2f}; sum of relative squares {sum(vs):.5f} (first order .015); G={G:.4f}")
G,vs=budget([1,1],.03,[1,.25]); print(f"  two alike, paid in 1 and 4 years: relative squares V/s {vs[0]:.5f} {vs[1]/.25:.5f} ratio {vs[1]/.25/vs[0]:.1f}; sum nu^2 V/s = {vs[0]+.25*vs[1]:.5f}")
print("E. value never shown: the two errors at a cost, units Sigma/nu; correctors at the tipping point against the good state")
Q=lambda v:2*sqrt(v/(2+v))
for c in (.05,.10,2/15,.15,1/6):
    b=3-1/c; s=sqrt(b*b-8); lo,hi=(-b-s)/2,(-b+s)/2
    assert isclose(W(lo),c) and isclose(W(hi),c) and isclose(lo*hi,2)
    print(f"  g chi/nu={c:.4f}: {lo:.3f} and {hi:.2f}; share {100*Q(lo)/Q(hi):.0f} per cent")
b=3-2*sqrt(2); print(f"  border {b:.4f}; cost .03: life {b/.03:.1f} y; cost .102: {b/.102:.1f} y")
L=(2/15)/.03; print(f"  example: life {L:.2f} y, swing 20 per cent: errors {100*sqrt(.5*.04*L):.0f} and {100*sqrt(4*.04*L):.0f} per cent")
print("F. value never shown, ten portfolios, noise times news 100 and nine times 1: largest pay times g/nu that a pattern can give")
f=lambda q:0 if q>=2 else (lambda r:r*(1-r)/(1+r))((4-q*q)/(4+q*q))
grid=[i/20000*2 for i in range(1,20000)]
small=max(9*f(q) for q in grid); allp=max(9*f(q)+f(10*q) for q in grid if 10*q<2)
print(f"  common one silent, nine corrected: {small:.4f} = 9 x {small/9:.4f}; common one corrected with k small ones, k=0..9:",
      ' '.join(f"{max(k*f(q)+f(10*q) for q in grid if 10*q<2):.4f}" for k in range(10)))
c=.5; v=min(x for x in ((-(3-9/c)-s*sqrt((3-9/c)**2-8))/2 for s in (1,-1))); print(f"  at g chi/nu=.5 the nine have v={v:.3f}")
print("G. checks: P<2(1-r)/r, monotone; bound of the single asset; share formula")
for i in range(1,1000):
    r=i/1000; assert P(r)<2*(1-r)/r and P(r)>P(r+.0005) and Rf(r)>Rf(r+.0005) and v_of(r)<Rf(r)**2/8 and isclose(W(v_of(r)),r*(1-r)/(1+r))
print("  ok")
print("H. value never shown, whole and equal differences: largest g chi/nu with the whole corrected too (k = root of the ratio of the variances of the mistakes)")
for n,ks in ((9,(10,3,2)),(499,(188,30,10))):
    for k in ks:
        m=max(((n*f(q)+f(k*q),q) for q in (2/k*i/40000 for i in range(1,40000))))
        print(f"  {n} differences, k={k}: {m[0]:.4f} (largest pay inside the interval: {m[1]*k<1.9999}); differences alone {n*(3-2*sqrt(2)):.2f}")
