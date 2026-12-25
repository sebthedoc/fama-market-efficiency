"""Best reply of one trader of ANY capacity S in the competitive two-state market (total price-taking capacity C, q=1/2, sigma=1).
v=v_+(l): 2C^2(v''+v')-2q sinh l v'+q(v(-l)-v)+(S/2)(1-p+2C v')^2=g, p=tanh(l/2). Policy iteration on an upwind chain is
avoided: Newton on central differences, continuation in S. Prints g/S against k=Vhat/2."""
import numpy as np
q=.5
def solve(C,Ss,n=1601):
    L=np.arcsinh((4+8*C*C)/q)+3;l=np.linspace(-L,L,n);h=l[1]-l[0];p=np.tanh(l/2);I=np.arange(n)
    D=np.zeros((n,n));D2=np.zeros((n,n));i=I[1:-1]
    D[i,i+1]=.5/h;D[i,i-1]=-.5/h;D2[i,i+1]=D2[i,i-1]=1/h**2;D2[i,i]=-2/h**2
    D[0,0]=-1/h;D[0,1]=1/h;D[-1,-1]=1/h;D[-1,-2]=-1/h   # ends: first order, inward drift
    wt=1/(1+2*q*np.cosh(l)+C*C)
    base=2*C*C*D2+np.diag(2*C*C-2*q*np.sinh(l))@D-q*np.eye(n)+q*np.eye(n)[::-1]
    z=np.zeros(n+1);out=[]
    for S in Ss:
        for it in range(60):
            v,g=z[:-1],z[-1];y=1-p+2*C*(D@v)
            r=np.append(wt*(base@v+S/2*y*y-g),v[n//2])
            J=np.zeros((n+1,n+1));J[:n,:n]=wt[:,None]*(base+(S*y*2*C)[:,None]*D);J[:n,n]=-wt;J[n,n//2]=1
            dz=np.linalg.solve(J,-r);z=z+dz
            if np.abs(dz).max()<1e-10*(1+np.abs(z).max()):break
        w=D@z[:-1];y=1-p+2*C*w
        out.append((S,z[-1]/S,w.max(),y.min(),np.abs(dz).max()))
    return out
def Vhat(C):
    l=np.linspace(-60,60,400001);om=1/np.cosh(l/2)**2;e=2*q/C**2;e=e
    with np.errstate(over='ignore',divide='ignore',invalid='ignore'):W=np.where(om>1e-290,np.exp(-e/om+e)/om,0)
    return (W*om).sum()/W.sum()
if __name__=='__main__':
    for C in [.3,1,3,10]:
        k=Vhat(C)/2;print('C=%g k=%.5f'%(C,k))
        for o in solve(C,np.array([.01,.03,.1,.3,1,3,10,30])*C):print('  S/C=%6.2f g/S=%.5f ratio to k %.4f  max w=%.2e min y=%.2e err %.0e'%(o[0]/C,o[1],o[1]/k,*o[2:]))
