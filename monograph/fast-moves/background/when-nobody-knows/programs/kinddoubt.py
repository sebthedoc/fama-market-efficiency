"""A kind of n things, all with a knower or none (chance g0 of all). Values independent. Each knower trades at rate c. In truth nobody knows.
People learn g from the orders of all. x = c^2 t for one thing."""
import numpy as np
rng=np.random.default_rng(5); N=20000
def run(n,p,g0,X,lo,hi):
    y=np.zeros((N,n)); x0=0; out=[]
    for x in X:
        y+=np.sqrt(x-x0)*rng.standard_normal((N,n)); x0=x
        u=p*np.exp(y-x/2); d=(1-p)*np.exp(-y-x/2); L=np.log(u+d).sum(1); g=1/(1+(1-g0)/g0*np.exp(-np.clip(L,-500,500)))
        m=g*((u/(u+d))[:,0]-p); out.append((round(x,2),round(float(g.mean()),2),round(float(m.std()+0*x),3) if p==.5 else round(float(24+(hi-lo)*m.mean()),1)))
        rms=float((m**2).mean()**.5); out[-1]+=(round(rms/np.sqrt(p*(1-p)),2),)
    return out
X=[.1,.25,.5,1,2,4,9]
for g0 in(.9,.99):
    for n in(1,5,20,100): print("long shot g0",g0,"n",n,"(x, mean g, average price, typical error/sd of value)",run(n,.05,g0,X,20,100))
    for n in(1,5,20,100): print("even g0",g0,"n",n,"(x, mean g, -, typical error/sd of value)",[(a,b,d) for a,b,c,d in run(n,.5,g0,X,20,100)])
