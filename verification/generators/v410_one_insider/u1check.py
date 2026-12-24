"""(U1), N=1: signs of the one-batch elasticities, closed forms against finite differences."""
import numpy as np
rng=np.random.default_rng(7); n=1000000
eta=rng.random(n); r=(1-eta)*rng.random(n)
y=eta/(1+eta); ph=1-y; psi=1-eta-r; D=eta+r+.5*(psi-r)*(1-2*y)
EA=psi*(.5+y*r)/(D*(1-r))
EG=((psi-r)*(y+r*ph)-(eta+r)*(1-2*r))/(2*D*(1-r))
Eg=1+.5*y*(psi-r)/D
print('min D %.3f  max E_A %.6f  min E_A %.2e  max E_gamma %.2e  min dlng/dlngamma %.3f'%(D.min(),EA.max(),EA.min(),EG.max(),Eg.min()))
n1=D*(1-r)*(1-EA); print('identity for 1-E_A:',np.abs(n1-(2*y*eta+r*(2*y-eta/2)-y*r*r)).max())
print('identity for E_gamma:',np.abs(EG*2*D*(1-r)-(-2*eta*y+r*(2*eta-4*y)+2*r*r*y)).max())
# finite differences: gamma=1, S=1; m=2tau, x=m/lam
m_=200000; eta,r,y=eta[:m_],r[:m_],y[:m_]; ok=(eta>.02)&(r>.01)&(1-eta-r>.02); eta,r,y=eta[ok],r[ok],y[ok]
lam=np.sqrt(y*(1-y)); tau2=r*lam/eta; eA=(1-eta-r)/(2*lam)
def sol(lg,lA):
    G=np.exp(lg); a=eA*np.exp(lA); lo=np.zeros_like(y); hi=np.full_like(y,.5)
    for _ in range(80):
        z=.5*(lo+hi); L=np.sqrt(z*(1-z)*G); f=z/(1-z)*(1+tau2/L)+2*a*L-1; lo=np.where(f<0,z,lo); hi=np.where(f<0,hi,z)
    L=np.sqrt(z*(1-z)*G); return np.log(((1-z)-z*tau2/L)/(2*L)), np.log((1-z)*G)
h=1e-5
a,b=sol(h,0),sol(-h,0); c,d=sol(0,h),sol(0,-h)
print('FD errors:',np.abs((a[0]-b[0])/(2*h)-EG[:m_][ok]).max(),np.abs((a[1]-b[1])/(2*h)-Eg[:m_][ok]).max(),np.abs((c[0]-d[0])/(2*h)-EA[:m_][ok]).max())
