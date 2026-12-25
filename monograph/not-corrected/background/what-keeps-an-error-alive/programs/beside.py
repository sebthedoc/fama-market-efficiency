"""Followers beside another mistake F: e = F + kap*m - x (x>=0: correctors, never on the side of the error), e>=0 over its life.
m(t) = sum of remembered changes of X = J + e. Tests, for falling weights K, q=kap*K(0)<1:
 P: e <= (F + kap*sum J_i K(t-t_i))/(1-q) at every date.   A: area to any date <= area of F + kap*(c*J+ - J-) + F(t)/L (F>=0), c=K0/L.
 Discrete time, weights K at multiples of h, so P is exact; A has an error of the order of h."""
import numpy as np
rng=np.random.default_rng(6);h=.05;Tm=60.;n=int(Tm/h);s=np.arange(n)*h
def mem(kind,p):
    K=np.exp(-p*s)*p if kind=='exp' else np.where(s<p,(1.466+1)/p*np.maximum(1-s/p,0)**1.466,0) if kind=='life' else np.where(s<p,1/p,0.)
    L={'exp':p,'life':1.466/p,'even':0}[kind];return K,L
def run(K,kap,F,J,corr):
    """returns e, stops when e would be <=0"""
    e=np.zeros(n);dX=np.zeros(n);q=kap*K[0]
    for i in range(n):
        past=dX[:i][::-1]@K[1:i+1] if i else 0.
        prev=e[i-1] if i else 0.
        # e=F+kap*(K0*(J+e-prev)+past)-x
        full=(F[i]+kap*(K[0]*(J[i]-prev)+past))/(1-q)
        if full<=1e-12: return e[:i],i
        e[i]=full*(1-corr[i]);dX[i]=J[i]+e[i]-prev
    return e,n
if __name__=='__main__':
    wP=wA=-9.;cnt=0;late=0
    for k in range(400):
        kind,p=[('exp',.5),('exp',.68),('life',50.),('exp',.1)][k%4];K,L=mem(kind,p);q=rng.uniform(.1,.95);kap=q/K[0]
        # other mistake: random steps, ends at a random date
        end=rng.uniform(2,40);F=np.zeros(n);v=0
        for i in range(n):
            if rng.random()<h*.5 or i==0:v=rng.exponential(1)
            F[i]=v*(s[i]<end)
        J=np.zeros(n)
        if k%2:
            for _ in range(3):J[rng.integers(0,n//2)]+=rng.normal(0,.5)
        corr=np.zeros(n) if k%3==0 else np.clip(rng.uniform(-1,1)+.5*np.sin(s*rng.uniform(0,3)),0,.95)
        e,T=run(K,kap,F,J,corr)
        if T<2:continue
        cnt+=1;news=np.convolve(J,K)[:T]
        wP=max(wP,np.max(e-(F[:T]+kap*news)/(1-q))/e.max())
        if not J.any(): late=max(late,(T*h-end))
        Jp=np.cumsum(np.maximum(J,0))[:T];Jm=np.cumsum(np.maximum(-J,0))[:T]
        B=np.cumsum(F[:T])*h+kap*(K[0]/L*Jp-Jm)+F[:T]/L
        wA=max(wA,np.max((np.cumsum(e)*h-B)/np.maximum(B,.05)))
    print('%d errors. P: largest excess over the bound / peak %.1e. A: largest excess, share of the bound %.3f (step %.2f). Without news the error outlives the other mistake by at most %.2f years'%(cnt,wP,wA,h,late))
    print('\nConstant other mistake 1, quiet past, no news, nobody corrects: first height, mean over 5, 10, 20, 40 years')
    for nm,kind,p,kap in[('survey .68, 1.2 y','exp',.68,1.2),('survey .49, 1.6 y','exp',.49,1.6),('survey .44, 1.7 y','exp',.44,1.7),('life, 8 y','life',50.,8.),('life, 12 y','life',50.,12.),('life, 19 y','life',50.,19.)]:
        K,L=mem(kind,p);e,T=run(K,kap,np.ones(n),np.zeros(n),np.zeros(n))
        print('%-18s q %.2f  first %.2f (1/(1-q) = %.2f)  means'%(nm,kap*K[0],e[0],1/(1-kap*K[0])),' '.join('%.2f'%e[:int(y/h)].mean() for y in(5,10,20,40)),' life of e',T*h)
    print('\nEven memory 10 years, one piece of news J=1, no other mistake: area/(kap J), against 1/(1-q)')
    for q in(.5,.8,.95):
        K,L=mem('even',10.);J=np.zeros(n);J[0]=1;e,T=run(K,q/K[0],np.zeros(n),J,np.zeros(n));print(q,'%.2f %.2f, stands %.1f years'%(e.sum()*h/(q*10),1/(1-q),T*h))
