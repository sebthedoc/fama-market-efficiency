"""Closed form for little borrowing without a cap. nu=1,w=.25,gamma=3,chi=.01."""
from math import log,sqrt
from scipy.optimize import brentq
nu,w,g,chi=1.,.25,3.,.01;h=w*sqrt(2*g*chi)
def sol(x,a):
    """y=nu e/h, r=rate/nu"""
    if x<=1: return x,1.
    if a>=x-1-log(x): return 1+log(x),1/(1+log(x))
    x1=brentq(lambda s:s-1-log(s)-a,1,1e6);y=(x+a*log(x1)*(x1/x)**(1/a))/(1+a);return y,(x/y-1)/a
def half(x,a):
    t=sol(x,a)[0]/2;z=brentq(lambda z:sol(z,a)[0]-t,1e-9,x);return log(x/z)
if __name__=='__main__':
    for a in(.3,1,2,5):print('f=30%% a %.1f: gap %.1f%% rate %.2f half %.1f months'%((a,)+(lambda q:(100*h*q[0],q[1]))(sol(.3/h,a))+(12*half(.3/h,a),)))
    x1=brentq(lambda s:s-1-log(s)-1,1,1e6);print('a=1: wealth runs short at a mistake of %.1f%%'%(100*x1*h))
    for f in(.1,.15,.3,.6,1.2,3.):
        y,r=sol(f/h,1.);Y,R=sol(f/h,1e9);print('a=1 f %.0f%%: gap %.1f%% rate %.2f half %.1f months | ample: gap %.1f%% rate %.2f half %.1f'%(100*f,100*h*y,r,12*half(f/h,1.),100*h*Y,R,12*half(f/h,1e9)))
