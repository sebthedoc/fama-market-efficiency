"""Example of the map: small-borrowing equation, wealth standing still. y=nu e/h solves dy/dT = pay(y), T=ln(nu f/h)."""
import math
nu,w,g,chi,f=1.0,.25,3.0,.01,.30
h=w*math.sqrt(2*g*chi); x0=nu*f/h; th0=math.sqrt(2*chi/g)/w
print('h %.4f  x %.3f  position that just pays the bill %.3f  ample from a = %.3f'%(h,x0,th0,x0-1-math.log(x0)))
def path(a,c,n=200000):
    """y on a grid of T from 0 (x=1) to ln x0; c = cap in units of th0, c>=1. Returns lists T,y"""
    T1=math.log(x0); dT=T1/n; y=1.0; Y=[y]
    for i in range(n):
        x=math.exp((i+1)*dT)
        yn=(y+dT*x/a)/(1+dT/a)              # all in, free: dy/dT=(x-y)/a, implicit step
        if (x-yn)/a<1: yn=y+dT               # wealth idle: pay = bill
        if x-yn>a*c: yn=x-a*c                # cap binds
        yn=min(yn,x); Y.append(yn); y=yn
    return dT,Y
for c,name in((1e9,'no cap'),(2.0,'cap %.2f times wealth'%(2*th0))):
    for a in (1e-6,.3,1.,2.,5.):
        dT,Y=path(a,c); y=Y[-1]; r=(Y[-1]-Y[-2])/dT/y
        if abs(y-(x0-a*c))<1e-6: r=x0/y
        j=next((i for i in range(len(Y)-1,-1,-1) if Y[i]<=y/2),None)
        T1=math.log(x0)
        t=(len(Y)-1-j)*dT if j is not None else T1+math.log(1/(y/2))
        print('%-24s a %.1f gap %.1f%% rate/nu %.2f half after %.1f months'%(name,a,100*y*h/nu,r,12*t/nu))
