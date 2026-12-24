"""One period, Gaussian value (sd sqrt2, noise sd 1, rent sqrt.2): best-reply iteration from different starts."""
import numpy as np
sv=2**.5;kap=.2**.5;n=241;v=np.linspace(-4.8,4.8,n)*sv;q=np.exp(-v*v/4);q/=q.sum()
y=np.linspace(-14,14,141);X=np.linspace(-8,8,3201);PH=np.exp(-.5*(y-X[:,None])**2)*(y[1]-y[0])/np.sqrt(2*np.pi)
def br(x):
    f=np.exp(-.5*(y[:,None]-x)**2)*q;P=(f@v)/f.sum(1);U=X*(v[:,None]-PH@P)-kap*abs(X);k=U.argmax(1);out=X[k].copy()
    d=X[1]-X[0];ok=(k>0)&(k<len(X)-1)&(X[k]!=0);i=np.where(ok)[0];a,b,c=U[i,k[i]-1],U[i,k[i]],U[i,k[i]+1];out[i]+=.5*d*(a-c)/(a-2*b+c);return out
rng=np.random.default_rng(0);S={'linear .3':.3*v,'linear 2':np.clip(2*v,-7,7),'reversed':-.5*v,'step':2*np.sign(v),'shifted':v*.5+1.5,'random':rng.normal(size=n),'oscillating':np.sin(6*v),'zero-ish':1e-3*v}
ref=None
for k,x in S.items():
    for t in range(400):
        x1=br(x);e=np.abs(x1-x)[q>1e-9].max();x=x+(.7 if t<200 else .3)*(x1-x)
        if e<1e-9:break
    if ref is None:ref=x
    print("%-12s iterations %d residual %.1e distance to first limit %.1e"%(k,t,e,np.abs(x-ref)[q>1e-9].max()),flush=True)
