# Units that makers deliver late: peak and low point.
import math
def low(orders_after=True,m=.5,T=1.,mu=2.,dt=.0005):
    # believers pay m in year 1 at a steady rate; makers start mu*(p-1) units a year (p>1), paid at market price
    # when delivered T years later; old holders stand on p = 1 + (units with believers) - (units made)
    n=s=0.; p=1.; q=[]; peak=(1,0); lo=(9,0); K=int(T/dt)
    cashB=cashM=cashO=0.
    for j in range(int(6/dt)):
        t=j*dt; q.append(mu*max(p-1,0) if (orders_after or t<1) else 0.)
        if t<1-1e-9:
            pn=.5*(p+math.sqrt(p*p+4*m*dt)); dn=m*dt/pn; n+=dn; cashB-=m*dt; cashO+=m*dt
        if j>=K:
            ds=q[j-K]*dt; s+=ds; cashM+=ds*p; cashO-=ds*p
        p=1+n-s
        if p>peak[0]: peak=(p,t)
        if p<lo[0] and t>.1: lo=(p,t)
    assert abs(cashB+cashM+cashO)<1e-9
    return peak,lo
if __name__=="__main__":
    print("late units, orders go on while p>1 :",low()); print("   half step",low(dt=.00025))
    print("late units, no orders after the money stops:",low(False))
    v1=2*((2/3)*(2**1.5-1)-1); print("   by hand, orders of year 1 only: p =",math.sqrt(2)-v1)