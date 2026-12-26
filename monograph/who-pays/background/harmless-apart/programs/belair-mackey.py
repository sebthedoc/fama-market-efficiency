"""Belair and Mackey (1989), eq. 3.7: x + Q/(1+R x) + exp(-x T) = 0. Largest real part of a root, by counting along a line. Q>1: supply answers less than demand."""
import cmath,math
def growing(R,Q,T):
    f=lambda v:(1j*v+cmath.exp(-1j*v*T))*(1+R*1j*v)+Q
    top=60.;N=120000;a=0.;p=f(0.)
    for i in range(1,N+1):
        q=f(top*(i/N)**2);a+=cmath.phase(q/p);p=q
    return round(((2 if R else 1)*math.pi/2-a)/math.pi)
for R,Q in((0.,2.),(2.,2.),(2.,10.),(.3,1.2),(.7,1.05)):
    print('memory',R,'supply over demand %.2f'%(1/Q),'number of growing roots at delay',{T:growing(R,Q,T) for T in(0.,.5,1.,2.,3.,4.,6.,10.)})
