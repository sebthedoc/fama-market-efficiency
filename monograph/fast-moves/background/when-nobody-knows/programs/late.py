# own check: kind of n things, nobody knows, values shown at random dates but none before a delay D; people learn by Bayes from each (own things independent given kind, as in the breaker's case)
import numpy as np
rng=np.random.default_rng(8); s=.3;b=3.;N=4000
def life(n,T,D,g0):
    # showings: first date of each thing D+Exp(T); LLR K against N at age a: x=V-P; K var q, N: V~s2a, P~e2 (independent)
    t=np.sort(D+rng.exponential(T,(N,n)),1); a=t; q=(s/b)*np.tanh(s*b*a); e2=s*s*(a-np.tanh(s*b*a)/(s*b)); v=s*s*a
    V=np.sqrt(v)*rng.standard_normal((N,n)); P=np.sqrt(e2)*rng.standard_normal((N,n))
    L=np.cumsum(-.5*np.log(q)-(V-P)**2/2/q+.5*np.log(v)+V*V/2/v,1)+np.log(g0/(1-g0))
    g=1/(1+np.exp(-np.clip(L,-500,500))); h=g<g0/2; k=np.where(h.any(1),h.argmax(1),n-1)
    when=t[np.arange(N),k]; err=g0*np.sqrt(s*s*(t[:,0]-np.tanh(s*b*t[:,0])/(s*b)))
    kk=np.where(h.any(1),h.argmax(1)+1,n+1)
    peak=g0*np.sqrt(s*s*(when-np.tanh(s*b*when)/(s*b)))
    return np.median(kk),round(float(np.median(when)),2),round(float(np.median(peak)),2)
print("n T delay g0: showings, years until g has halved, typical error of a thing just before (log points)")
for n in(10,100):
    for T in(5,):
        for D in(0,2,5,10):
            for g0 in(.5,.9,.99): print(n,T,D,g0,life(n,T,D,g0))
