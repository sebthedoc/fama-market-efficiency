"""How many shown values end the error when the knower followed the best plan (Statement 1), g fixed up to T. F common part, value_i=root(v)F+root(1-v)*own, shown just before T.
N: M ~ N(0,1-s) independent of F. K: F ~ N(M,s). Belief from the shown values by Bayes, error = g (E_K - E_N)."""
import numpy as np
rng=np.random.default_rng(8);R=60000
def ln(m,V): return -.5*np.log(V)-.5*m*m/V
for g0 in(.9,.99):
  for tau in(2,20):
    s=2/(1+np.sqrt(1+4*tau))
    for v in(.2,.5,.8):
        F=rng.standard_normal(R); M=rng.standard_normal(R)*(1-s)**.5; S=np.zeros(R); n2=(1-v)/v; o=[g0*(1-s)**.5]; h=None; G=[]
        for m in range(1,61):
            S+=F+rng.standard_normal(R)*n2**.5; x=S/m; W=n2/m
            D=np.log(g0/(1-g0))+ln(x-M,s+W)-ln(x,1+W); g=1/(1+np.exp(-D)); EK=(M*W+x*s)/(s+W); EN=x/(1+W)
            o.append(float(np.sqrt(((g*(EK-EN))**2).mean()))); G.append(float(g.mean()))
            if h is None and o[-1]<=o[0]/2: h=m
        print("g",g0,"tau",tau,"v",v,"error after 0,1,2,3,5,10,20:",[round(o[i],2) for i in(0,1,2,3,5,10,20)],"halved after",h,"belief after 1,3,10",[round(G[i],2) for i in(0,2,9)])
for tau in(.5,2,20,100):
    s=2/(1+np.sqrt(1+4*tau));w=1/s-1; print("tau",tau,"evidence/(1-g)^2: plan of Statement 1",round((w+np.log(s))/2,3),"best plan, first order",round((2*w-1+np.exp(-2*w))/8,3))
