"""One buyer of all parts whom nobody expects. Her order x=T h; the price answers it as it answers noise, R=lam/E_p (units sigma_z=Sigma=kappa=1).
1. the trial order of the proof (a proved lower bound, evaluated in floating point); 2. her best order in a span of decaying memories (a lower
bound that is close to the best); 3. the formulas for two or more expected buyers. Runs in about ten seconds."""
import numpy as np, axis as X
from scipy.optimize import minimize_scalar
def trial(m):
    M=X.market(m); w,W=M['w'],M['W']; R=1/M['Ep']; k=M['twok']/2; S=2*(1-M['b'].real)
    def s(le):
        e=np.exp(le); Me=(W*S/(w*w+e*e)).sum(); B=(W*S/(w*w+e*e)*R.real).sum(); return (Me/2-k)**2/(4*B) if Me>2*k else 0
    o=minimize_scalar(lambda q:-s(q),bounds=(-12,3),method='bounded'); return -o.fun,np.exp(o.x)
def best(m,y,nb=70):
    M=X.market(m,y); w,W,lam=M['w'],M['W'],M['lam']; k=M['twok']/2; s=1j*w; R=lam/M['Ep']
    e=[(1-lam*M['b'])/(M['a']+s),-lam/M['Ep']]
    l=np.exp(np.linspace(np.log(M['a']*.3),np.log(3e3),nb)); B=np.sqrt(l)[:,None]/(l[:,None]+s)
    q0=((B*W)@B.conj().T).real; qR=((B*(2*R.real*W))@B.conj().T).real; r=[((B*W)@z.conj()).real for z in e]
    def J(lT):
        T=np.exp(lT); Q=q0/T+qR; d=np.sqrt(np.diag(Q)); u,U=np.linalg.eigh(Q/d[:,None]/d); j=u>1e-11*u[-1]
        return sum(.5*(((U[:,j].T@(z/d))**2)/u[j]).sum() for z in r)-k*T
    o=minimize_scalar(lambda q:-J(q),bounds=(-6,8),method='bounded'); return M['twok']/M['V0'],M['V']/M['twok'],-o.fun/lam
if __name__=='__main__':
    for m in(2,3,5,20): t=trial(m); print('m',m,'trial order, share in the limit of small rents: %.3f (eps %.3f)'%t,'| best found at (2k/V0, V/2k, share):',*['(%.1e %.2f %.4f)'%best(m,y) for y in(1e2,1e3,1e4,1e6)],flush=True)
    for y in(3.,40.): print('m 20, large rent: %.3f %.2f %.4f'%best(20,y))
    print('expected buyers J: V/2k and share of each',[(J,((J-.5)/(J-1))**2,1/(J*(2*J-1))) for J in(2,3,4)])
