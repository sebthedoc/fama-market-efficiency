"""Height of the error at which it starts to pay to ask whether anybody knows. Spread of F=1, share left Sig if K. R=fear for shares of wealth, z=cost/wealth.
exact: 1 = exp(R z) * [(1-g) exp(-P^2/2) + g exp(-(M-P)^2/(2 Sig))], M=P/g; n things of separate luck of like height: exponents times n."""
from math import exp,log
def P(g,z,R=3,Sig=.5,n=1):
    f=lambda p:(1-g)*exp(-n*p*p/2)+g*exp(-n*(p*(1-g)/g)**2/(2*Sig))-exp(-R*z)
    a,b=0.,50.
    for _ in range(100):
        m=(a+b)/2
        if f(m)>0:a=m
        else:b=m
    return a
print("cost/wealth | g=0.99 0.9 0.7 0.5 | g=0.9 with 16, 64 things of separate luck | rough formula g=0.9")
for z in(.0001,.001,.003,.01,.03):
    g=.9; r=(2*3*z/((1-g)*(1+(1-g)/(g*.5))))**.5
    print(f"{z:6} | "+" ".join(f"{P(g,z):.2f}" for g in(.99,.9,.7,.5))+" | "+" ".join(f"{P(.9,z,n=n):.2f}" for n in(16,64))+f" | {r:.2f}")
