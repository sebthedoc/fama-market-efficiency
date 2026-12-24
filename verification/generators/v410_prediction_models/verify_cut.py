"""Statement C(iv): matched mean gap, tightenings of any size, several gap laws. Floating point; fixed seed."""
import numpy as np
from scipy.optimize import brentq
g=np.random.default_rng(2);bad=0;n=0;low=9
r=lambda z,p,c:np.where(z<p,z,np.where(z<p+c,p,z-c))
laws={'exp':g.exponential(1,20000),'normal':abs(g.normal(size=20000)),'t3':abs(g.standard_t(3,20000)),'uniform':g.random(20000)*2,'two-point':np.where(g.random(20000)<.8,.3,2.)+.01*g.random(20000)}
for nm,z in laws.items():
    for _ in range(60):
        p,c=np.quantile(z,g.uniform(.05,.8)),z.std()*g.exponential(1);c2=c*g.random()
        a=r(z,p,c2);m=a.mean();m0=r(z,p,c).mean()
        if m-m0<1e-6: continue
        q=brentq(lambda y:r(z,y,c).mean()-m,p,z.max()+1);b=r(z,q,c)
        x=np.sort(z);d=r(x,p,c2)-r(x,q,c);s=np.sign(np.where(abs(d)<1e-9,0,d));s=s[s!=0]
        n+=1;single=(np.diff(s)!=0).sum()<=1 and s[0]<0
        t=(a*a).mean()/(b*b).mean();low=min(low,t);bad+=not(single and t>1-1e-9)
print('cases',n,'smallest ratio of mean squares cap/charge %.6f'%low,'failures',bad)
