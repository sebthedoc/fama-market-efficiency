"""Free coming and going, no randomness in the mistake, d=0: e=(h/nu)(1+ln(nu f/h)). Yearly figures in per cent of value."""
from math import log,sqrt,exp
nu,w,g,chi=1.,.25,3.,.01;h=w*sqrt(2*g*chi);E=lambda f:f if f<=h/nu else h/nu*(1+log(nu*f/h))
print('h %.2f edge %.2f'%(100*h,100*h/nu))
for f in(.05,.15,.3,.6,1.2):
    e=E(f);t=e/2;tf=t if t<=h/nu else h/nu*exp(t*nu/h-1)
    print('mistake %.0f%% gap %.1f%% fall a year %.1f points, rate/nu %.2f, half after %.1f months'%(100*f,100*e,100*min(nu*f,h),min(nu*f,h)/e/nu,12*log(f/tf)/nu))
# delay L with a stroke at rate la: smallest L with la*int_0^L exp(((g-1)chi-la)t)dt>=1
for c in(.02,.034):
    k=.1-(g-1)*c;print('stroke 0.1 a year, bill %.3f: nobody comes if the delay is %.1f years or more'%(c,-log(1-k/.1)/k))
