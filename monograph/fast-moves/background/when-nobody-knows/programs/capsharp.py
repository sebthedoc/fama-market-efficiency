"""Sharp cap for a normal value: maximise g/(1-g) E[V^2 x/(1+x)^2], E x=(1-g)/g, x(V)=N-mass over K-mass at the price V/(1+x). V fully seen in K (best)."""
from math import exp,pi
N=1200; Z=[(i+.5)*8/N for i in range(N)]; W=[2*exp(-z*z/2)/(2*pi)**.5*8/N for z in Z]
def x(v2,mu):
    if v2<=mu: return 0.
    a,b=0.,1.
    for _ in range(40):
        m=(a+b)/2
        if v2*(1-m)/(1+m)**3>mu:a=m
        else:b=m
    return a
print("g, sharp RMS error in N (normal value), simple cap")
for g in(.2,.5,.6,.7,.8,.9,.95,.99):
    if g<=.5: print(g,round((g/(4*(1-g)))**.5,2),"same"); continue
    a,b=0.,64.
    for _ in range(40):
        mu=(a+b)/2
        if sum(w*x(z*z,mu) for z,w in zip(Z,W))>(1-g)/g:a=mu
        else:b=mu
    B=g/(1-g)*sum(w*z*z*(lambda y:y/(1+y)**2)(x(z*z,mu)) for z,w in zip(Z,W))
    print(g,round(B**.5,2),round((g/(4*(1-g)))**.5,2))
print("share of markets that can have errors nobody made of size r spreads: at most 1/(1+4r^2)",[(r,round(1/(1+4*r*r),3)) for r in(.5,1,2,3)])
