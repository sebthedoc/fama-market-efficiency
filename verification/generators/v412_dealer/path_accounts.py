"""Two-state news (values +-1, reversion a=1, sigma=1). Simulated fair price paths and distorted ones.
Checks, on what an outsider sees: (1) the movement account; (2) the account of each price level;
(3) pay = covariation of price and flow; (4) spread of the averages over single paths. Floating point."""
import numpy as np
rng=np.random.default_rng(20261224)
N,T,dt=4000,40.,1e-3; n=int(T/dt)
def run(rule):
    mu=np.where(rng.random(N)<.5,1.,-1.); p=np.zeros(N)
    al=np.exp(-dt); mv=np.zeros(N); er=np.zeros(N); cov=np.zeros(N); rev=np.zeros(N); fl=np.zeros(N)
    lev=np.array([-.6,-.2,.2,.6]); h=.05
    occ=np.zeros((4,N)); J=np.zeros((4,N))
    for t in range(n):
        c=rule(p); x=c*(mu-p)/(1-p*p)
        dQ=x*dt+np.sqrt(dt)*rng.standard_normal(N)
        # exact two-point Bayes step, then the news
        xh=c*(1-p)/(1-p*p); xl=c*(-1-p)/(1-p*p)
        l=np.exp((xh-xl)*dQ-.5*(xh**2-xl**2)*dt); q=(1+p)/2; q=q*l/(q*l+1-q)
        rev+=(mu-p)*dQ
        flip=rng.random(N)<(1-al)/2; mu=np.where(flip,-mu,mu)
        pn=al*(2*q-1); d=pn-al*p
        mv+=d*d; er+=(mu-pn)**2*dt; cov+=d*dQ; fl+=dQ**2
        for i,y in enumerate(lev):
            occ[i]+=d*d*(abs(p-y)<h)/(2*h); J[i]+=p*(p>y)*dt
        p=pn
    return mv/T,er/T,cov/T,rev/T,fl/T,occ.mean(1)/T,J.mean(1)/T
se=lambda z:z.std()/np.sqrt(N)
rule=lambda p:1.2*np.sqrt(np.clip(1-p*p,1e-6,None))*(1-.4*p*p)
mv,er,cov,rev,fl,occ,J=run(rule)
V=er.mean()
print('movement %.4f (%.4f)   2a(V0-V) %.4f (%.4f)'%(mv.mean(),se(mv),2*(1-V),2*se(er)))
print('price-flow covariation %.4f (%.4f)  revenue from later truth %.4f (%.4f)  flow volatility^2 %.4f'%(cov.mean(),se(cov),rev.mean(),se(rev),fl.mean()))
print('ceiling sqrt(movement)*noise %.4f'%np.sqrt(mv.mean()*fl.mean()))
for y,o,j in zip([-.6,-.2,.2,.6],occ,J): print('level %5.1f  movement at the level %.4f   2a*mean[p;p>y] %.4f'%(y,o,2*j))
# an outsider who sees the path f*p instead of p: profit of the squared contract per unit of time
for f in (.8,1.2):
    # E movement f^2 mv ; claimed fair: 2a(1-V') with V' = E(mu-f p)^2 = 1-(2f-f^2)E p^2
    Ep2=1-V; Vp=1-(2*f-f*f)*Ep2
    print('path stretched by %.1f: movement %.4f, account asks %.4f, dealer gains %+.4f'%(f,f*f*mv.mean(),2*(1-Vp),f*f*mv.mean()-2*(1-Vp)))
print('spread over single paths of length %g: movement - 2a(V0-V): sd %.3f'%(T,(mv-2*(1-er)).std()))
