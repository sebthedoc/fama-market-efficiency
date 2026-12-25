"""One knower of F (normal, spread 1), trading at rate a costs k a^2/2 a year. T=1, S=1, tau=T/(k S)^2.
People sure (g=1): Sigma_T=2/(1+sqrt(1+4tau)), Sigma=1-(1-Sigma_T)t, b=Sigma_T/(k Sigma). Plan a=b(F-P), P=g M the actual price (kept from g=1).
N (nobody knows): dy=dB; M is the estimate if K: dM=b Sigma(dy-b(M-P)dt); log odds of K move by b(M-P)dy-b^2(M-P)^2dt/2."""
import numpy as np
rng=np.random.default_rng(5); R=8000; m=1500
for g0 in(.99,.9,.5):
    for tau in(.5,2,20,100,1000,1e4):
        ST=2/(1+np.sqrt(1+4*tau)); k=tau**-.5; dS=1-ST
        # steps even in log Sigma where Sigma gets small
        S=np.exp(np.linspace(0,np.log(ST),m+1)); t=(1-S)/dS; M=np.zeros(R); l=np.full(R,np.log(g0/(1-g0))); e=[]; G=[]
        for i in range(m):
            g=1/(1+np.exp(-l)); b=ST/(k*S[i]); d=t[i+1]-t[i]; q=b*(1-g)*M; dy=rng.standard_normal(R)*d**.5
            M=M+ST/k*(dy-q*d); l=l+q*dy-q*q*d/2
            g=1/(1+np.exp(-l)); e.append(np.sqrt(((g*M)**2).mean())); G.append(g.mean())
        j=int(np.argmax(e)); print(f"g {g0} tau {tau:g} uncertainty left {ST:.3f} | people sure, error at T {dS**.5:.2f} | error at T/4, T/2, T:",*(round(float(e[np.searchsorted(t[1:],q-1e-9)]),2) for q in(.25,.5,1)),f"highest {e[j]:.2f} at {t[j+1]:.2f}T | belief at T {G[-1]:.2f}",flush=True)
