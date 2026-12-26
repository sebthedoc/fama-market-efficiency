# Own books for market M. State: people S,B; units U,s; debt D; price P. Every trade is booked: units at the new price, cash from flows, rest by debt.
# U' = P'-1+s'. Debt after trading = D + P'(U'-U) - flows. Lenders allow min(l*Pv*U', C), Pv follows P with a delay. Two quadratics; nearest root.
import math,sys
def run(dt,tau=.005,l=.8,C=.98*.64*.2/.36,mu=.1,kap=2.,a=.1,gam=.8,v=.8,d=.04,c=.015,z=.015,T=60,leave=0.):
    B=.01;S=.99;e=v*B;P=Pv=1+e;U=e;s=0.;D=min(l*P*U,C);R=[];cash=P*U-D;doors=0.
    start=P*U-D; paid=0.; gone=False
    for i in range(int(T/dt)):
        R.append((i*dt,P-1,s,U,D))
        I=gam*B*S; own=P*U-D; dr=a*own+c*P*U+(d+z)*D-d*U-v*I   # money that leaves the accounts this moment, a year
        extra=0.
        if leave and not gone and I<a*B and B>.02: gone=True; extra=leave*own
        B+=dt*(I-a*B); S-=dt*I
        s+=dt*mu*(kap*(P-1)-s) if 1+kap*(P-1)>0 else dt*mu*(-1-s)
        out=dr*dt+extra; Pv+=(P-Pv)*dt/tau
        k=s-1-U                                   # units bought = P'+k ; debt' = D+out+P'(P'+k)
        def q(A,Bc,Cc):
            X=Bc*Bc-4*A*Cc
            return [] if X<0 else [(-Bc-math.sqrt(X))/2/A,(-Bc+math.sqrt(X))/2/A]
        r=[p for p in q(1,k-l*Pv,D+out-l*Pv*(s-1)) if l*Pv*(p-1+s)<=C+1e-12 and p-1+s>=-1e-12]
        r+=[p for p in q(1,k,D+out-C) if l*Pv*(p-1+s)>=C-1e-12]
        if not r: raise SystemExit('no price at %.3f'%(i*dt))
        N=min(r,key=lambda p:abs(p-P)); Un=N-1+s; paid+=N*(Un-U); doors-=out; D=D+out+N*(Un-U); U=Un; P=N
        assert P*U-D>-1e-9
    # check: units; and own money = start + doors + gains (gains = P*U change less units bought at cost)
    return R
def rep(R,dt):
    e=[r[1] for r in R]; t=max(range(len(e)),key=e.__getitem__); top=e[t]; b=min(range(t,len(e)),key=e.__getitem__); low=e[b]
    up=lambda x:next(i for i in range(t+1) if e[i]>=x*top)*dt
    dn=lambda x:max(i for i in range(t,b) if e[i]>=x*top)*dt
    bk=lambda x:next((i for i in range(b,len(e)) if e[i]>=x*low),None)
    m=round(dt**-1/12); j=max(range(len(e)-m),key=lambda i:e[i]-e[i+m]); g=max(e[min(i+m,t)]-e[i] for i in range(t))/top
    f=lambda x:'%.2f'%((bk(x))*dt) if bk(x) else '-'
    print('  top %.3f low %.3f | up 10-40 %.2f 40-90 %.2f | down 90-40 %.2f 40-10 %.2f | back 90-40 %.2f 40-10 %.2f | month %.3f->%.3f = %.0f%% of fall at year %.1f, units %.3f | best month of rise %.0f%%'%(top,low,up(.4)-up(.1),up(.9)-up(.4),dn(.4)-dn(.9),dn(.1)-dn(.4),(bk(.4)-bk(.9))*dt,(bk(.1)-bk(.4))*dt if bk(.1) else float('nan'),1+e[j],1+e[j+m],100*(e[j]-e[j+m])/(top-low),j*dt,R[j][2],100*g),flush=True)
for dt in (.001,.0005): print('M, step',dt); rep(run(dt),dt)
print('lenders a tenth of a year behind'); rep(run(.001,tau=.1),.001)
print('no loans-like share .5'); rep(run(.001,l=.5,C=9),.001)
print('kap .01 (hardly any units)'); rep(run(.001,kap=.01),.001)
print('60 per cent leave when the crowd turns'); rep(run(.001,leave=.6),.001)
