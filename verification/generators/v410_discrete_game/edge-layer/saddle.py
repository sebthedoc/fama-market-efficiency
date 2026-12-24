"""Finite-volume test of the slow width equation. Belief: psi on n cells, heat flow in the fixed frame, killed at the edges Q+-L, uniform source so that mean(psi)=ell=1+l;
the width variable o (half-width = L+a*o) is carried separately: d(phibar)=dt-dA/2L, o=-L*phibar. Feedback l=-kap*o.
Loss (units a^2, relative to the linear best reply): E l^2/2 + a E o^2. Prediction of dy: best kap=sqrt(2a), return rate L*kap, Var o=L sw^2/(2 kap), sw^2=.07.
All gains use the same flow Q. Args: a n paths T seed"""
import numpy as np, sys
a=float(sys.argv[1]); n=int(sys.argv[2]); M=int(sys.argv[3]); T=float(sys.argv[4]); rng=np.random.default_rng(int(sys.argv[5]))
L=3**.5; dt=3/n**2; fac=np.array([.35,.5,.71,1,1.41,2,2.8]); kap=fac*(2*a)**.5; F=len(fac)
# lattice loss rate at mean 1: averaged stationary equation, solved exactly
P=.5*np.eye(n)+.25*(np.eye(n,k=1)+np.eye(n,k=-1)); st=np.linalg.solve(np.eye(n)-P,np.ones(n)); r0=1/st.mean()     # source per step for mean 1
x=(np.arange(n)+.5)/n*2-1; psi=np.tile(st/st.mean(),(F,M,1)); w=np.zeros((F,M)); N=int(T/dt); burn=int(.2*N)
S=np.zeros((F,M,2)); lag=int(round(1/(L*(2*a)**.5)/dt)); ref=None; cc=np.zeros(F); vv=np.zeros(F); nb=0
for k in range(N):
    s=rng.random(M)<.5; new=.5*psi
    i=np.flatnonzero(s); j=np.flatnonzero(~s)
    new[:,i,:-1]+=.5*psi[:,i,1:]; new[:,j,1:]+=.5*psi[:,j,:-1]
    kill=.5*np.where(s[None],psi[:,:,0],psi[:,:,-1])/n; w+=(r0-kill)*(dt/r0)          # phibar, time scaled so that the mean loss rate is 1
    l=kap[:,None]*L*w                                                                  # l=-kap*o, o=-L*w
    new+=(1+l-new.mean(2))[:,:,None]; psi=new
    if k>=burn: o=-L*w; S[:,:,0]+=l*l; S[:,:,1]+=o*o
    if k>=burn and (k-burn)%lag==0:
        if ref is not None: cc+=(ref*w).mean(1); vv+=(ref*ref).mean(1); nb+=1
        ref=w.copy()
S/=N-burn; loss=.5*S[:,:,0]+a*S[:,:,1]
print("a=%g n=%d paths=%d T=%g; predicted best gain sqrt(2a)=%.4f"%(a,n,M,T,(2*a)**.5))
for q in range(F):
    pr=L*.07/(2*kap[q]); th=(.5*kap[q]**2+a)*pr; dl=loss[q]-loss[3]
    print("gain/sqrt(2a) %.2f: Var o %.3f (pred %.3f) loss %.5f (pred %.5f) loss-loss(1) %+.5f +- %.5f; return rate %.3f (pred %.3f)"%(fac[q],S[q,:,1].mean(),pr,loss[q].mean(),th,dl.mean(),dl.std()/M**.5,-np.log(max(cc[q]/vv[q],1e-9))/(lag*dt),L*kap[q]))
