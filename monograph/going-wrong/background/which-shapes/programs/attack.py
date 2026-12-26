"""Attack on the main shape. Written anew: other clearing (borrowers trade towards their limit at a finite
speed, lenders count the price of the moment, no delay of value), other demand, those who see it coming."""
import math, random, sys, time
N=dict(gam=.8,a=.1,v=.8,l=.8,C=.98*.64*.2/.36,d=.04,c=.015,z=.015,mu=.1,kap=2.)   # the market M
def sim(q,T=45,dt=.0005,rho=100.,dem='line',act=None,p=0.,late=0.,sigB=0.,sigy=0.,seed=0,B0=.01):
    a,v,l,C,d,c,z,mu,kap=(q[k] for k in 'a v l C d c z mu kap'.split()); R=random.Random(seed)
    B=B0;S=1-B;s=0.;y=0.;w=0.;U=0.;D=0.;cash=0.;x=0.;P=1.;t=0.;path=[];doors=0.;lent=0.;paid=0.;loss=0.;left=False
    Us=0.;xs=0.;q0=[0.]*max(1,int(late/dt));gain=0.;seen=0.
    f=(lambda w:1+w) if dem=='line' else (lambda w:1/max(1e-9,1-w))   # w = units the others are short of
    for i in range(int(T/dt)):
        if i%10==0: path.append((t,P-1,B,s))
        I=q['gam']*B*S
        if sigB: w+=-w*dt+sigB*math.sqrt(2*dt)*R.gauss(0,1); I*=math.exp(w-sigB*sigB/2)
        I=min(I,S/dt)
        E=P*U+cash-D                       # own money: units and idle cash less debt
        lc=l
        if act=='lenders' : lc=min(l,p*P/(P+max(U,1e-9)))
        fl=v*I+d*U-a*max(E,0)-c*P*U-(d+z)*D
        turn=I<a*B and B>.05
        if act=='leave' and turn and not left: left=True; seen=p        # share p sells within weeks and is gone
        k=0.
        if seen>0: k=min(seen,rho*dt*p); seen-=k
        want=0. if E<=0 else min(E/(P*(1-lc)),(E+C)/P)
        dU=min(1.,rho*dt)*(want-U)-k*U
        dU=max(-U,dU)
        if act=='short':                   # foreseers with money for p units; they sell once price > value+.1 and cover as it comes
            tg=min(p,max(0.,P-1.1)*2); dx=min(1.,rho*dt)*(tg-x)
        else: dx=0.
        q0.append(P); Pb=q0.pop(0) if late else P; Pb=Pb or 1.
        ds=dt*(mu*(max(0,1+kap*(Pb-1))-1)-mu*s)
        if sigy: y+=-y*dt+sigy*math.sqrt(dt)*R.gauss(0,1)
        Pn=f(U+dU-s-ds-x-dx+y); Pm=.5*(P+Pn)
        cash+=fl*dt-Pm*dU; doors+=fl*dt; paid+=Pm*dU; gain+=Pm*dx
        if k and E>0: cash-=k*E; doors-=k*E
        U+=dU;s+=ds;x+=dx;P=Pn
        # cash settles debt; a shortage is lent
        if cash<0: D-=cash; lent-=cash; cash=0.
        elif D>0: r=min(cash,D); D-=r; cash-=r; lent-=r
        if U<1e-6 and D>cash and E<0: loss+=D-cash; D=0.; cash=0.; U=0.
        B+=dt*(I-a*B);S-=dt*I;t+=dt
    return path,abs(doors+lent-paid-cash)*1.,loss
def tm(p,i,j,L,up):
    for n in range(i,j):
        u,w=p[n][1],p[n+1][1]
        if (u<L<=w) if up else (u>L>=w): return p[n][0]
def facts(p):
    n=len(p)-1;i=max(range(n+1),key=lambda k:p[k][1]);j=min(range(i,n+1),key=lambda k:p[k][1]);H=p[i][1];Lw=p[j][1];h=p[1][0]-p[0][0];m=round(1/12/h)
    g=lambda b,a:round(b-a,2) if a is not None and b is not None else None
    k=max(range(i,max(i+1,j)),key=lambda k:p[k][1]-p[min(k+m,n)][1])
    o=dict(top=round(H,3),low=round(Lw,3),up1040=g(tm(p,0,i,.4*H,1),tm(p,0,i,.1*H,1)),up4090=g(tm(p,0,i,.9*H,1),tm(p,0,i,.4*H,1)),
      dn9040=g(tm(p,i,n,.4*H,0),tm(p,i,n,.9*H,0)),dn4010=g(tm(p,i,n,.1*H,0),tm(p,i,n,.4*H,0)),
      month=(round(1+p[k][1],3),round(1+p[min(k+m,n)][1],3)),mdn=round((p[k][1]-p[min(k+m,n)][1])/(H-Lw),3),
      mup=round(max(p[min(k+m,i)][1]-p[k][1] for k in range(i+1))/H,3))
    if Lw<-.005: o['back9010']=g(tm(p,j,n,.1*Lw,1),tm(p,j,n,.9*Lw,1))
    return o
if __name__=='__main__':
    t0=time.time();sel=sys.argv[1:] or ['a','b','c']
    def go(nm,**k): p,m,ls=sim({**N,**k.pop('q',{})},**k); print(f'{nm}: loss {ls:.3f} money {m:.0e} {facts(p)}',flush=True)
    if 'a' in sel:
        print('A. other clearing, step and speed')
        go('speed 100, dt .0005');go('speed 100, dt .00025',dt=.00025);go('speed 300',rho=300.);go('speed 30',rho=30.);go('all buyers can be won twice as fast',q=dict(gam=1.6));go('others spend a fixed sum (1/P)',dem='sum');go('building a year late',late=1.);go('no loans',q=dict(l=0.,C=0.));go('no units',q=dict(kap=0.))
    if 'b' in sel:
        print('B. those who see it coming')
        for x in(.1,.3,.6,.9): go(f'share {x} of borrowers leaves when the crowd turns',act='leave',p=x)
        for x in(.01,.02,.05,.1,.2): go(f'short sellers with money for {x} units',act='short',p=x)
        for x in(.9,1.0,1.1): go(f'lenders keep the share below {x} P/(P+U)',act='lenders',p=x)
    if 'c' in sel:
        print('C. chance, 60 paths, medians')
        for sb,sy in((.3,0),(0,.02),(.3,.02)):
            F=[facts(sim(N,dt=.0025,rho=100.,sigB=sb,sigy=sy,seed=i,B0=.02)[0]) for i in range(60)]
            med=lambda k:sorted((f.get(k) or 0) for f in F)[30]
            print(f'talk {sb} price {sy}:',{k:med(k) for k in('top','low','up1040','up4090','dn9040','dn4010','back9010','mup','mdn')},'break>=.5:',sum(f['mdn']>=.5 for f in F),flush=True)
    print(f'[{time.time()-t0:.0f} s]')
