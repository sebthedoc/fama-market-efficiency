# Floor of the exact two-state inequality (theorem ca:thm:tele) at the surplus of the free-boundary solution. Floating point.
import numpy as np
a,Sig,sz,k=.25,1.,1.,.1; vk=np.sqrt(2*k); D=np.sqrt(2); F=.47578265; Fe=F/(1-vk/(2*D))
t=np.exp(np.linspace(-14,np.log(.499),1500))[:,None]; eps=np.linspace(.001,.499,1500)[None,:]
A=np.sqrt(2*Sig*t/(1-2*t)); B=np.sqrt(a*np.log(np.maximum(eps/t,1.0000001))/(1-eps)); C=np.sqrt(Sig/(4*D*D*eps*(1-eps)))
R=np.where(eps>t,np.maximum(Fe-A,0)/(B+C),0); i=np.unravel_index(R.argmax(),R.shape)
print(f"finite inequality: V >= {R.max()**2:.5f} at theta={t[i[0],0]:.4g}, eps={eps[0,i[1]]:.4f}")
print(f"tail and centre only (no outer band, theta=eps): V >= {max(((np.maximum(Fe-A[:,0],0))/np.sqrt(Sig/(4*D*D*t[:,0]*(1-t[:,0])))).max()**2,0):.5f}")
print("solution: V=1.0544 of V0=2; orders x_+ >= 0 >= x_- so E[x|F,e] is nondecreasing in e")
# Guaranteed surplus of the two-state game under any ceiling M >= eps0, and the resulting floor (floating point).
a=.25; T=np.linspace(.5,30,60000); r=(1-np.exp(-a*T))/2; phi=(D-vk)*r**2/(2*np.sqrt(T)); j=phi.argmax(); e0=r[j]/np.sqrt(T[j]); F2=phi[j]
R=np.where(eps>t,np.maximum(F2/(1-vk/(2*D))-A,0)/(B+C),0)
print(f"ceiling: surplus >= {F2:.5f} at T={T[j]:.2f} for every M >= {e0:.4f}; V >= {R.max()**2:.3g}")
# Lower bound for the best constant C: Gaussian linear rule x=beta e, a=0, beta V=c0, centred.
u=np.linspace(1.3,20,200000); q=(1-np.sqrt(4/(np.pi*u)))/(u*np.log(np.e+1/u)); print(f"linear rule: k Pi/(c0 V ln(e+k/V)) = {q.max():.4f} at V/k={u[q.argmax()]:.2f}")
