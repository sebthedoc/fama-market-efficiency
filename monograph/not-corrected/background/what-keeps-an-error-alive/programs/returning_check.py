"""Own check of a returning error, q>1, q/M<b<a: jump to E, even fall at speed v, wait. Rule while it stands: (q-1)e>=D, D=-(F+qH). Exact fading by RK2, two steps."""
import numpy as np
def run(a,b,M,q,E,A,d,wait,h,cyc=8):
    v=.99*(A-d*(1-np.exp(-E)));T=E/v;n=int(round(T/h));h1=T/n;F,H=1e-6*E,0.;out=[]
    H=-F/q
    f=lambda F,H,e:(-a*F+b*e,-(H+e)/M)
    for c in range(cyc):
        D0=-(F+q*H);mn=9;ar=0
        for i in range(n):
            e0=E-v*i*h1;e1=E-v*(i+1)*h1;mn=min(mn,(q-1)*e0+F+q*H)
            k=f(F,H,e0);g=f(F+h1*k[0],H+h1*k[1],e1);F+=h1*(k[0]+g[0])/2;H+=h1*(k[1]+g[1])/2;ar+=h1*(e0+e1)/2
        D1=-(F+q*H);F*=np.exp(-a*wait);H*=np.exp(-wait/M);out.append((D0,mn,D1))
    return T,ar/(T+wait),out[-1]
for h in(.01,.002):
    for p in((1.2,1.,2,1.5,.02,.04,.05,15),(.15,.13,20,1.5,.22,.04,.05,110),(.15,.13,20,1.5,.22,.04,.05,60)):
        T,m,(D0,mn,D1)=run(*p,h);print('h=%.3f'%h,p,'lasts %.2f y, mean %.5f; 8th: D before %+.1e, least margin %+.1e, D at end %+.1e'%(T,m,D0,mn,D1))
