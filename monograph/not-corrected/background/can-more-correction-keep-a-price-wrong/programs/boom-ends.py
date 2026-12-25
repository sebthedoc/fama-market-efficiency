import random
from math import log
random.seed(1); m1=m2=0
for _ in range(2000):
    a=random.uniform(.2,1);w=a*random.uniform(.05,.95);k=random.uniform(.05,2);g=random.uniform(.3,5);al=random.uniform(-2,3);c=a-w
    s=random.uniform(.1,5);G=g*random.uniform(.05,.95);h=1e-5
    P=lambda s,G:(1+s)*(k+c*s)-G*s
    Q=lambda s,G:(g-G)*(a-G/(1+s))
    B=lambda s,G:al*log(s)-(1+al)*log(1+s)+(al-1)*log(g-G)
    D=(P(s+h,G)-P(s-h,G)+Q(s,G+h)-Q(s,G-h)+P(s,G)*(B(s+h,G)-B(s-h,G))+Q(s,G)*(B(s,G+h)-B(s,G-h)))/(2*h)
    m1=max(m1,abs(D-(c*(1+s)-g/(1+s)+al*(k/s-w)))/(1+abs(D)))
    F=1-G/g; e=F/(1+s); V=F-e; dF=g*e*(1-F)-a*F; dV=k*e-w*V; de=dF-dV
    ds=(dV*e-V*de)/e**2; m2=max(m2,abs(ds-P(s,G))/(1+abs(ds)),abs(-g*dF-Q(s,G)))
print('largest relative miss: identity D %.1e, change of variables %.1e'%(m1,m2))
