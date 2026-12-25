"""Numbers of the section on news that jumps. One jump size (one), rate R, reversion a, noise one, no charge. Runs in seconds.
g(tau): what a trader earns who trades in each block on the news of the block before. floor: the counting bound at that surplus."""
import numpy as np
from scipy.stats import norm
from scipy.optimize import minimize_scalar
def two_point(R,a,t):               # pocket version: only 'jump or no jump' in the block is used
    q=1-np.exp(-R*t); z=norm.isf(q); mean_wt=(1-np.exp(-a*t))/(a*t)
    gap=R*t*mean_wt/q               # E[news|jump]-E[news|none]
    return q,z,norm.pdf(z),gap,(1-np.exp(-a*t))/(a*t)*norm.pdf(z)*gap/np.sqrt(t)*1/np.sqrt(t)*np.sqrt(t)
rng=np.random.default_rng(0)
def g(R,a,t,n=400000):              # increasing coupling, by simulation with stratified normals
    k=rng.poisson(R*t,n); z=np.zeros(n); idx=np.repeat(np.arange(n),k); np.add.at(z,idx,np.exp(-a*t*rng.random(len(idx)))); z-=R*(1-np.exp(-a*t))/a
    G=norm.ppf((np.arange(n)+.5)/n); return (1-np.exp(-a*t))/(a*t)*np.mean(np.sort(z)*G)/np.sqrt(t)
def hP(l):                          # entropy of a Poisson variable, nats
    j=np.arange(0,200); from scipy.stats import poisson; p=poisson.pmf(j,l); p=p[p>0]; return -(p*np.log(p)).sum()
def floor(G,R,a,S0=0.):
    b=0
    for dl in np.geomspace(1e-4,3,400)/max(R,a):
        v=(1-np.exp(-2*a*dl))/(2*a*dl)-((1-np.exp(-a*dl))/(a*dl))**2; n=(S0+R)/(2*a)*((np.exp(2*a*dl)-1)/(2*a*dl)-1)
        b=max(b,dl/(2*hP(R*dl))*max(G-np.sqrt(S0+np.exp(2*a*dl)*R*v),0)**2-n)
    return b
if __name__=='__main__':
    print('table, floor and ceiling over V0: jumps only %.4f %.4f; with steady news %.4f %.4f'%(floor(.852,1,.5),1-.852**2,floor(1.355,1,1,1.),1-1.355**2/2))
    for R,a in((.1,.05),(.1,.1),(.1,.5),(1,.5)):
        V0=R/(2*a); print('R',R,'a',a,'V0',V0,'root V0',V0**.5)
        for t in(1,2,4): q,z,f,gap,_=two_point(R,a,t); w=(1-np.exp(-a*t))/(a*t)*f*gap/np.sqrt(t); print('  block',t,'q %.4f z %.4f density %.4f gap %.4f pocket %.4f simulated %.4f, limit sqrt(Sigma) %.4f'%(q,z,f,gap,w,g(R,a,t),R**.5))
        ts=np.geomspace(.2,10,25)/max(a,R)**.5; G=max(g(R,a,t,100000) for t in ts); fl=floor(G,R,a)
        print('  best g %.4f; error between %.3f and %.3f of V0; typical error between %.3f and %.3f; rough V0 root %.3f'%(G,fl/V0,1-G*G/R,fl**.5,(V0*(1-G*G/R))**.5,V0**.5))
