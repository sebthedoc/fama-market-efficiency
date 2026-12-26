# Where a rise ends: one book (invented numbers).
# V=1. Price rises gradually. Believers buy all that is sold: by old holders, makers, bettors.
# Paid from own money m and new loans; loans = min(l p n, C). Stops: own money gone, or belief.
import math
pc=lambda d,k:d/(d-k)
def height(sell,m,bel=5.,l=0.,C=math.inf,n0=.2,make=lambda p:0.,gate=math.inf,stake=0.,y=0.,d=0.,i=0.,N=40000):
    n=n0; debt=min(l*n0,C); own=m; p=1.; dp=(bel-1)/N; hit=[]; paid=got=0.; D0=debt; shorted=False; dry=None
    def buy(dn,p2):
        nonlocal n,debt,own,paid
        D2=max(debt,min(l*p2*(n+dn),C)); cost=.5*(p+p2)*dn; need=cost-(D2-debt)
        if need>own+1e-12: return False
        own-=need; paid+=cost; debt=D2; n+=dn; return True
    while p<bel-1e-9:
        if not shorted and p>=gate:
            shorted=True
            if stake and not buy(stake,p): return p,"bettors",hit,own
            hit.append(f"bettors outbid at {p:.2f}")
        p2=p+dp
        if not buy(sell(p2)-sell(p)+make(p2)-make(p),p2): return p,"own money",hit,own
        p=p2
        if l and debt>=C-1e-9 and not any("lenders" in h for h in hit): hit.append(f"lenders' total at {p:.2f}")
        if i and dry is None and i*debt>y+d*n: dry=p; hit.append(f"interest above payouts from {p:.2f}")
        assert abs((m-own)+(debt-D0)-paid)<1e-9
    return bel,"belief",hit,own
if __name__=="__main__":
    lin=lambda p:p-1
    pw=lambda e:(lambda p:1-p**-e)
    def show(nm,*a,**k):
        h,w,hit,own=height(*a,**k); print(f"{nm:62s} {h:5.2f}  {w:10s} {'; '.join(hit)}")
    show("a1 rare good, holders sell slowly",pw(.5),.5); show("a2 rare good, holders sell readily",pw(1.5),.5); show("a3 same, believers can buy it all",pw(1.5),3.5)
    for m in (.02,.1,.5,1.5): show(f"loans l=.8 C=.5 own money {m}",lin,m,l=.8,C=.5,y=.02,d=.035,i=.055)
    b=pc(.04,.005)
    for W in (.1,.29,.31,1): show(f"bettors who know the value, stake={W}, bet from {b:.2f}",lin,.5,gate=b,stake=W)
