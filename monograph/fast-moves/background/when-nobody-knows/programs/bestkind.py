"""As bestplan.py, for n things of separate luck, each with its own knower or none has. People learn whether there are knowers from all orders."""
import numpy as np
rng=np.random.default_rng(6); m=500
for g0 in(.9,.5):
  for tau in(2,20):
    for n in(1,16,64,256):
        R=max(60,6000//n); ST=2/(1+np.sqrt(1+4*tau)); k=tau**-.5; S=np.exp(np.linspace(0,np.log(ST),m+1)); t=(1-S)/(1-ST); M=np.zeros((R,n)); l=np.full((R,1),np.log(g0/(1-g0))); e=[];G=[]
        for i in range(m):
            g=1/(1+np.exp(-l)); b=ST/(k*S[i]); d=t[i+1]-t[i]; q=b*(1-g)*M; dy=rng.standard_normal((R,n))*d**.5
            M=M+ST/k*(dy-q*d); l=l+(q*dy-q*q*d/2).sum(1,keepdims=True); g=1/(1+np.exp(-l)); e.append(float(np.sqrt(((g*M)**2).mean()))); G.append(float(g.mean()))
        j=int(np.argmax(e)); f=n*(1-g0)**2/2*(1/ST-1+np.log(ST))
        print(f"g {g0} tau {tau} things {n}: highest {e[j]:.2f} at {t[j+1]:.2f}T, at T {e[-1]:.2f}, belief at T {G[-1]:.2f}; evidence by formula at fixed g {f:.3f}",flush=True)
