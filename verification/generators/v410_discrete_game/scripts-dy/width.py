"""Limit belief with constant impact and centred trade: psi on the band, heat flow in the fixed frame, killed at the Brownian edges, reborn uniformly.
Lattice: n cells on [-L,L], L=sqrt3, dt=(L/n)^2; given the step s=+-1 of Q: psi'_i=(psi_i+psi_{i+s})/2. Mean of psi kept at 1.
Prints mean profile error, mean rebirth rate (theory 1), growth rate of the variance of w_t=t-A_t/2L, sd of the local rate over unit time."""
import numpy as np, sys
n=int(sys.argv[1]); M=int(sys.argv[2]); T=float(sys.argv[3]); rng=np.random.default_rng(int(sys.argv[4])); dt=3/n**2
x=(np.arange(n)+.5)/n*2-1; psi=np.tile(1.5*(1-x*x),(M,1)); burn=int(3/dt); N=int(T/dt); A=np.zeros(M); mean=np.zeros(n); rec=[]
for k in range(burn+N):
    s=rng.random(M)<.5; new=.5*psi
    new[s,:-1]+=.5*psi[s,1:]; new[~s,1:]+=.5*psi[~s,:-1]
    kill=.5*np.where(s,psi[:,0],psi[:,-1])/n; new+=kill[:,None]; psi=new
    if k>=burn:
        A+=kill; 
        if k%50==0: mean+=psi.mean(0)
        if (k-burn+1)%int(1/dt)==0: rec.append(A.copy())
mean/=mean.mean(); rec=np.array(rec); t=np.arange(1,len(rec)+1); w=t[:,None]*int(1/dt)*dt-rec
v=w.var(1); h=len(t)//4
print("n %d paths %d T %g: rebirth rate %.4f+-%.4f; max |mean psi-1.5(1-x^2)| %.3f; Var w/t at t=%d,%d,%d: %.4f %.4f %.4f (rel. error %.2f)"%(n,M,T,A.mean()/(N*dt),A.std()/M**.5/(N*dt),abs(mean-1.5*(1-x*x)).max(),t[h],t[2*h],t[-1],v[h]/t[h],v[2*h]/t[2*h],v[-1]/t[-1],(2/M)**.5))
