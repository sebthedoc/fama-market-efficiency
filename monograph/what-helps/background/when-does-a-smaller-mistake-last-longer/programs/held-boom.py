"""From which sure end on is the held error less than the free boom?"""
def boom(cap,mu=.12,a=.8,c=4.,v=2.,lam=.8,rho=7/3,F=1.,d=0.,H=400,dt=.002):
    z=1.;t=0.;area=0.;neg=0.;peak=-9
    def f(F,z):
        e=F-lam*(z-1)
        if cap is not None: e=min(e,cap)
        ep=max(e,0)
        return c*ep*(1-F/v)-a*F, mu*(1+rho*ep/lam)-mu*z, e
    tend=None
    while t<H:
        k1=f(F,z);k2=f(F+dt/2*k1[0],z+dt/2*k1[1]);k3=f(F+dt/2*k2[0],z+dt/2*k2[1]);k4=f(F+dt*k3[0],z+dt*k3[1])
        e=k1[2]; peak=max(peak,e); q=math.exp(-d*t); area+=max(e,0)*dt*q; neg+=max(-e,0)*dt*q
        F+=dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); z+=dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); t+=dt
    return peak,f(F,z)[2],area,neg
import math
print("sure end | sum above value, no correctors | with the fall below value | held at 0.15")
for d in (.02,.021,.022,.043,.044,.045):
    p,l,A,N=boom(None,d=d,H=250,dt=.004); print(d,round(A,2),round(A+N,2),round(.15/d,2))
