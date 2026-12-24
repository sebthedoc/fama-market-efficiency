"""Hidden shrinking band under mean reversion: de=-a e dt+noise, reflection at +-L0 exp(-a t), p from dp=-a p dt+dQ (Sigma=sigma_z=1).
Checks that Q has the law of a Brownian motion and that the error stays uniform and unrelated to the past flow."""
import numpy as np
rng=np.random.default_rng(3); a,L0,T=.5,1.7,1.5; M=60000
for N in (1500,6000):
    dt=T/N; L=L0; e=rng.uniform(-L,L,M); Q=np.zeros(M); feats=[]; c=.5826*(2*dt)**.5
    for k in range(N):
        L=L0*np.exp(-a*(k+1)*dt); dB=dt**.5*rng.standard_normal(M); e=e*(1-a*dt)+dt**.5*rng.standard_normal(M)-dB
        dx=np.maximum(e-(L-c),0)-np.maximum(-(L-c)-e,0); e-=dx; Q+=dB+dx
        if (k+1)%(N//5)==0: feats.append(Q.copy())
    D=np.diff(np.array([0*Q]+feats),axis=0)
    F=np.vstack([np.ones(M),D,D**2,D[:-1]*D[1:],D**3]).T; r2=[]
    for y in (e,e*e):
        b=np.linalg.lstsq(F,y,rcond=None)[0]; r2.append((1-((y-F@b)**2).mean()/y.var())*M/(F.shape[1]-1))
    k4=((Q-Q.mean())**4).mean()/Q.var()**2
    print("steps %d: Var Q_T/T %.4f (1), kurtosis %.3f (3), corr of increments %.4f (0 +- %.4f), E e^2/(L_T^2/3) %.4f (1), R2 of e, e^2 on past flow / pure noise %.2f %.2f (about 1)"%(N,Q.var()/T,k4,np.corrcoef(D[0],D[1])[0,1],M**-.5,(e*e).mean()*3/L**2,*r2))
