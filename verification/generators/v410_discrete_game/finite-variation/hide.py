"""Reflecting orders in a band, a=0, Sigma=sigma_z=1, L=sqrt3: is the flow a Brownian motion, and is e uniform given the flow? Discretised reflection, step dt.
Regresses e_T, e_T^2-1 and the next flow increment on features of the past flow; an R^2 at the noise level nf/M means: nothing visible."""
import numpy as np, sys
dt=float(sys.argv[1]); M=int(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3])); L=3**.5; T=4.; N=int(T/dt); S=int(.05/dt)
e=rng.uniform(-L,L,M); Q=np.zeros(M); mx=np.zeros(M); mn=np.zeros(M); I=np.zeros(M); TV=np.zeros(M); G=[]; X=np.zeros(M)
def step(e):
    db=rng.standard_normal(M)*dt**.5; y=e+rng.standard_normal(M)*dt**.5-db
    dx=np.maximum(y-L,0)-np.maximum(-L-y,0); return y-dx,dx+db,dx
for k in range(N):
    e,dq,dx=step(e); Q+=dq; X+=dx; TV+=abs(dx); mx=np.maximum(mx,Q); mn=np.minimum(mn,Q); I+=Q*dt
    if (k+1)%(N//8)==0: G.append(Q.copy())
G=np.array(G); d=np.diff(np.vstack([np.zeros(M),G]),axis=0); F=[np.ones(M),*d,*(d**2),*(abs(d)),*(d[:-1]*d[1:]),d[-1]*d[-3],mx,mn,(mx-Q),(Q-mn),(mx-Q)**2,I,I*Q,Q**3,np.minimum(mx-Q,.5),np.minimum(Q-mn,.5)]
F=np.array(F).T; e0=e.copy(); q=np.zeros(M); x=np.zeros(M)
for k in range(S): e,dq,dx=step(e); q+=dq; x+=dx
def r2(y): c=np.linalg.lstsq(F,y,rcond=None)[0]; return 1-((y-F@c)**2).sum()/((y-y.mean())**2).sum()
print("dt %.0e M %d: Var Q_T/T %.4f, kurtosis Q_T %.3f, corr of increments %.4f (se %.4f); total variation rate %.4f (theory %.4f)"%(dt,M,Q.var()/T,((Q/Q.std())**4).mean(),np.mean([np.corrcoef(d[i],d[i+1])[0,1] for i in range(7)]),M**-.5/7**.5,TV.mean()/T,1/L))
print("   R^2 on %d features (noise level %.5f): e %.5f, e^2 %.5f, next flow increment %.5f, next order (hidden drift) %.5f; R^2 of next order on the trader's e^3: %.3f"%(F.shape[1],F.shape[1]/M,r2(e0),r2(e0**2),r2(q),r2(x),np.corrcoef(x,e0**3)[0,1]**2))
