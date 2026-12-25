"""Closed forms with a cap, little borrowing. y=nu e/h, x=nu f/h."""
from math import log,sqrt
import numpy as np
from scipy.optimize import brentq
def sol(x,a,c):
    eta=1. if c>=1 else (c+1/c)/2
    if x<=eta: return x,1.,'nobody'
    y=eta*(1+log(x/eta))
    if x-y<=a*min(c,1): return y,eta/y,'ample'
    if c<=1: return x-a*c,x/(x-a*c),'cap'
    x1=brentq(lambda s:s-1-log(s)-a,1,1e6);Lq=log(x1)*(x1/x)**(1/a)
    if x-Lq>=(1+a)*c: return x-a*c,x/(x-a*c),'cap'
    y=(x+a*Lq)/(1+a);return y,(x/y-1)/a,'short'
def half(x,a,c):
    t=sol(x,a,c)[0]/2;z=brentq(lambda z:sol(z,a,c)[0]-t,1e-9,x);return log(x/z),sol(z,a,c)[2]
def border(x,c,hi=60):return brentq(lambda a:(sol(x,a,c)[2]=='cap')-.5,1e-6,hi)
if __name__=='__main__':
    nu,w,g,chi=1.,.25,3.,.01;h=w*sqrt(2*g*chi);t0=sqrt(2*chi/g)/w;x=.3/h
    for cap in(.65,t0/2):
        c=cap/t0;print('cap %.3f c %.2f x %.2f cap binds up to a=%.2f'%(cap,c,x,border(x,c)),'pay %.1f points a year'%(100*h*(1 if c>=1 else (c+1/c)/2)))
        for a in(.3,1,border(x,c)*.999,border(x,c)*1.001,2,5):
            y,r,s=sol(x,a,c);H=half(x,a,c);print('  a %.2f gap %.1f%% rate %.2f half %.1f months (%s, at half: %s)'%(a,100*h*y,r,12*H[0],s,H[1]))
    print('x 10');
    for c in(.5,2,4):
        b=border(10,c);print(' c',c,'border a=%.2f rate %.2f to %.2f'%(b,sol(10,b*.9999,c)[1],sol(10,b*1.0001,c)[1]))
        A=np.linspace(.02,b*.9999,4000);H=[half(10,a,c) for a in A];i=min(range(len(A)),key=lambda j:H[j][0]);j=next(j for j,q in enumerate(H) if q[1]!='cap')
        print('  halfway leaves the cap at a=%.2f (time over ln2: %.3f); shortest at a=%.2f (%.3f); ample %.2f'%(A[j],H[j][0]/log(2),A[i],H[i][0]/log(2),half(10,1e9,c)[0]/log(2)))
    print('c=2 a=2 x=4:',sol(4,2,2),' c=.5 a=3 x=4:',sol(4,3,.5))
    print('bound on 1/(1-Lambda), cap 10, w .05, nu .2, f .3, gamma 1: %.2f'%(.2*.3/(10*.05**2)))
