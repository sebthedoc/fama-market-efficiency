# When do bets that are lost raise the price? One book, any trades. No loans.
# Old holders stand on p = 1 + n - x. Believers buy units at the pace p^gam (gam=-1: the same money whatever the price;
# 0: the same number of units; 1: they chase the price). Bettors: stake L w while in, bought back as they lose.
import math
def run(gam,w0,L,p0,scale,steps=40000,delay=20,wait=4000,out_at=None,leave=0.,down=0.):
    n=x=0.; w=w0; p=1.; cB=cW=cO=0.; on=False; shift=0.
    for j in range(steps+wait):
        dn=scale/steps*p**gam if j<steps else 0.
        tgt=L*max(w,0) if on else 0.
        if not on and w0 and p>=p0: on=True
        dx=(tgt-x)/delay
        if dx>0: dx=min(dx,max(0,1+n-x-p0+shift))
        if out_at and j>=out_at: dx=-x/delay; on=False if j>out_at else on
        if out_at and j>=out_at: w0=0
        # old holders: 'leave' = share of units bought back that finds no old seller; 'down' = holders ask less because of the bets
        if dx<0: shift+=leave*(-dx)
        if down: shift=-down*(1-math.exp(-j/steps*3)) if on or x>1e-9 else shift
        pn=1+n+dn-x-dx+shift; q=.5*(p+pn)
        cB-=dn*q; cW+=dx*q; cO+=(dn-dx)*q; n+=dn; x+=dx; p=pn; w=W0+cW-p*x
    return p,-cB,W0-(cW-p*x+W0),x
p0=.04/.035
print("believers buy at the pace p^gam; bettors' start money .8, one unit for each unit of money")
print(" gam | price without bets | with bets, all closed | bettors' loss | (p^2-1)/2 - spent - loss")
for gam in (-1,-.5,0,.5,1):
    lo,hi=0,20
    for _ in range(40):                      # the same height, 3.00, without bets
        m=.5*(lo+hi); W0=0
        if run(gam,0,1,p0,m,steps=4000,wait=0)[0]<3: lo=m
        else: hi=m
    W0=0; a=run(gam,0,1,p0,m); W0=.8; b=run(gam,W0,1,p0,m,out_at=40000)
    print(f"{gam:4} | {a[0]:.3f} | {b[0]:.3f} | {b[2]:.3f} | {(b[0]**2-1)/2-b[1]-b[2]:+.1e}")
print("share of the units bought back that finds no old seller (same money, 4)")
for lv in (0,.25,.5,1): W0=.8; print(f"  {lv}: {run(-1,W0,1,p0,4.,out_at=40000,leave=lv)[0]:.3f}")
print("old holders ask less for good because of the bets, by up to")
for dn in (0,.05,.1,.2,.3): W0=.8; print(f"  {dn}: {run(-1,W0,1,p0,4.,out_at=40000,down=dn)[0]:.3f}")
