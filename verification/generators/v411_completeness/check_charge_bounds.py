# Units: news variance, noise variance and charge are 1; v = error. a = reversion rate (V0 = 1/(2a)).
# UP(v,a,th) = sup_eps {1-eps - th*B(eps,v)}, B the volume bound of Section N14; LOW = explicit rules.
import numpy as np
f=lambda s:np.where(s<1,.25*s*(3-s)**2,1.)
Sg=np.geomspace(.05,1e5,160)[:,None]
def B(e,v,a):
    Lam=np.sqrt(v)*np.geomspace(1.2,6,60)[None,:]
    g=1.5/Lam*(1-(v+e*Sg)/Lam**2-a*(v+e*Sg)-e)-np.sqrt(f(v/Lam**2))*np.sqrt(2*e/Sg)
    return max(0,g.max())
def UP(v,a,th,ne=160):
    e0=1-np.sqrt(max(0,1-2*a*v))
    es=np.concatenate([[0],np.geomspace(1e-7,1,ne)])
    # monotone pieces: B decreases in eps, so on [e1,e2] the value is at most 1-e1-th*B(e2); this makes the grid rigorous up to rounding
    es=es[es>=e0] if e0>0 else es
    es=np.unique(np.concatenate([[e0],es]));b=[B(e,v,a) for e in es]
    return max(1-es[i]-th*b[min(i+1,len(es)-1)] for i in range(len(es)))
hull=lambda v:1-1/np.sqrt(3*v) if v>=.75 else 4*v/9
if __name__=='__main__':
    print('a=0. v, rule (lower), upper hidden, upper all orders, ratios')
    for v in (.75,1,2,3,5,10,30,100,1000):
        l=hull(v);h=UP(v,0,1);g=UP(v,0,.5);print('%7.2f %.4f %.4f %.4f  %.3f %.3f  hidden gap*v^1.5=%.3f'%(v,l,h,g,h/l,g/l,(h-l)*v**1.5),flush=True)
    print('a>0, at the peak. charge/sqrt(V0), best explicit threshold rule, upper hidden, upper all, ratios, error interval of the peak / (kappa^2 V0^2/3)^(1/3): hidden, all')
    from math import exp,sqrt
    s=(np.arange(2000)+.5)/2000
    for r in (.003,.01,.03,.1,.2,.3,.4):
        V0=1/r**2;a=.5/V0;low=-9
        for L in np.geomspace(1.02,3*sqrt(V0),400):
            al=a*L*L
            if al>1: break
            w=np.exp(-al*s*s/2);vb=(s*s*w).sum()/w.sum()
            low=max(low,(1-al*vb)*(1-1/L)-al*al*vb/4-al*sqrt(vb)/L)
        vs=(V0**2/3)**(1/3);res=[]
        for th in (1,.5):
            v=np.array([x for x in vs*np.geomspace(.02,8,60) if x<V0]);u=np.array([UP(x,a,th,60) for x in v])
            ok=v[u>=low];res.append((u.max(),ok.min()/vs,ok.max()/vs))
        print('%.3f  %.4f  %.4f %.4f  %.3f %.3f   [%.2f,%.2f] [%.2f,%.2f]'%(r,low,res[0][0],res[1][0],res[0][0]/low,res[1][0]/low,*res[0][1:],*res[1][1:]),flush=True)
