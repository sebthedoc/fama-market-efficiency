"""Recomputation of the decisive points with own code (closed inversion of Pi, own books with new units)."""
import math,sys
class K:
    def __init__(s,**k):
        s.sig=None;s.neg=False;s.sat=0.;s.__dict__.update(k);s.g=s.d+s.z;s.th=1-s.g/s.a
        s.eb=(1-s.l)/(2*s.l-1) if s.l>.5 else None;s.eC=(-1+math.sqrt(1+4*s.C/s.l))/2
    def b(s,e):
        e=e if s.neg else max(e,0.)
        if s.sig: h,m,w=s.sig;q=(e-m)/w;return s.b0+h/(1+math.exp(-q)) if q>-600 else s.b0
        return max(0.,s.b0+s.beta*e/(1+s.sat*e))
    def D(s,e): return min(s.l*(1+e)*e,s.C)
    def N(s,e): return e*((1+e)+(s.c*(1+e)-s.d)/s.a)-s.th*s.D(e)
    def Pi(s,e): return e+e*e/2-s.D(e)
    def F(s,e): return s.b(e)*(1-s.N(e)/s.v)
def reduced(m,B,T,dt,q=0.,R=0.,rec=None):
    """q: share of believers lost at each break; R: years without loans after a loss"""
    top=m.Pi(m.eb);bot=m.Pi(m.eC);l=m.l;k=2*l-1;hi=False;pi=1e-6;t=0.;loss=0.;downs=0;off=-1.;last=0.;se=0.;n=0;mb=1.
    while t<T:
        if t<off: e=-1+math.sqrt(1+2*pi);N=e*((1+e)+(m.c*(1+e)-m.d)/m.a);pi_=pi
        else:
            e=-1+math.sqrt(1+2*(pi+m.C)) if hi else m.eb-math.sqrt(max(0.,m.eb**2-2*pi/k)) ;N=m.N(e)
        dB=B*(m.b(e)*(1-B)-m.a);B+=dt*dB;pi+=dt*(m.v*dB+m.a*(m.v*(B-dt*dB)-N));t+=dt;se+=e*dt
        if t>=off and not hi:
            pi=max(pi,0.)
            if pi>=top: hi=True
        elif hi and pi<=bot:
            hi=False;downs+=1;last=t;B*=1-q;mb=min(mb,B)
            if pi<0:
                loss-=bot;pi=0.
                if R: off=t+R
        else: pi=max(pi,0.) if not hi else pi
        if B<1e-4: return 'dies %.0f'%t,downs,loss/t,se/t,mb
    return 'lasts',downs,loss/T,se/T,mb
def books(m,B,T,tau,dt,mu=0.,kap=0.):
    """cash, debt, units with s new units; everybody values anew after a break-down (lenders' price is reset)"""
    e=.05;s=0.;U=e;Pv=1+e;Db=min(m.l*Pv*U,m.C);E=(1+e)*U-Db;t=0.;loss=0.;br=0;hi=False;se=0;last=0
    while t<T:
        E1=E*(1-m.a*dt)+m.v*B*m.b(e)*(1-B)*dt+U*(m.d-m.c*(1+e))*dt-m.g*Db*dt
        B+=dt*B*(m.b(e)*(1-B)-m.a);Pv+=dt*(1+e-Pv)/tau;s2=s+dt*(mu*kap*e-mu*s)
        # units after: x+s2; (1+x)(x+s2)-min(lPv(x+s2),C)=E1+U(x-e)
        best=None
        w=1+s2-U-m.l*Pv;q=s2-m.l*Pv*s2+U*e-E1;r=w*w-4*q
        if r>=0:
            x=(-w+math.sqrt(r))/2
            if x>=-s2 and m.l*Pv*(x+s2)<=m.C: best=x
        w=1+s2-U;q=s2-m.C+U*e-E1;r=w*w-4*q
        if r>=0:
            x=(-w+math.sqrt(r))/2
            if x>=-s2 and m.l*Pv*(x+s2)>m.C and (best is None or x>best): best=x
        s=s2
        if best is None:                      # own money gone: all units sold, price at the bottom
            x=-s;rev=E1+U*(x-e);loss+=max(0.,-rev);E=0.;U=0.;Db=0.;Pv=1+x
        else:
            x=best;E=max(0.,E1+U*(x-e));U=x+s;Db=(1+x)*U-E
        e=x;t+=dt;se+=e*dt
        if e>m.eC: hi=True
        elif hi and e<m.eb*.9: hi=False;br+=1;last=t
        if B<1e-4: break
    return 'B=%.4f'%B,br,'last break %.0f of %.0f'%(last,T),'loss/yr %.4f'%(loss/t),'mean e %.3f'%(se/t)
D4=dict(a=.152,b0=.105,beta=.669,v=.176,l=.895,C=1.089,d=.049,c=.018,z=.017)
def maxF(m,hi,n=20000): return max(m.F(hi*i/n) for i in range(1,n+1))/m.a
w=sys.argv[1]
if w=='half':
    # limit l->1/2: s=e/e_b, B constant; time on the low part and at the top, both in one unit
    vh=100.;mm=.99*math.sqrt(200);b0=.05
    bh=min((.98/(1-s*s/(2*vh))-b0)/s for s in [mm*i/4000 for i in range(1,4000)])
    def G(B):
        n=2000;tl=bl=0.
        for i in range(n):
            s=(i+.5)/n;r=B*(1-B)*(b0+bh*s)-s*s/(2*vh)
            if r<=0: return None
            tl+=(1-s)/r/n;bl+=(1-s)/r/n*(b0+bh*s)
        r=mm*mm/(2*vh)-B*(1-B)*(b0+bh*mm)
        if r<=0: return None
        th=(mm-1)**2/2/r if False else (mm*mm/2-mm+.5)/r
        return (bl+th*(b0+bh*mm))/(tl+th)*(1-B)-1
    print('limit: beta^=%.4f'%bh,[(B/20,G(B/20) and round(G(B/20),3)) for B in range(1,20)])
    lo,hi=.4,.8
    for _ in range(50):
        x=(lo+hi)/2
        if G(x)>0: lo=x
        else: hi=x
    print('B*=%.5f, slope %.3f'%(lo,(G(lo+1e-4)-G(lo-1e-4))/2e-4))
    for l in (.65,.6,.55,.52,.505):
        eb=(1-l)/(2*l-1);eC=mm*eb
        m=K(a=1.,b0=b0,beta=bh/eb,v=vh*eb*eb,l=l,C=l*(1+eC)*eC,d=0.,c=0.,z=0.)
        f=maxF(m,2*eC)
        if f>=.98: m.beta*=1-(f-.98)*1.1;f=maxF(m,2*eC)
        T=2*(2*l-1)*100;print(l,'maxF/a %.4f'%f,'P_b %.1f'%(1+eb),'P_C %.1f'%(1+eC),reduced(m,.56,T,(2*l-1)/3000))
elif w=='sig':
    m=K(a=.5,b0=.499,beta=0,sig=(2.007699,.24779,.0002),v=.06249844,l=.9,C=.280969,d=.475,c=0.,z=0.)
    print('Pi(eC) %.6f'%m.Pi(m.eC),'maxF/a %.6f'%max(maxF(m,2.),maxF(m,.26)));print(reduced(m,.8,1000.,.001))
elif w=='d2':
    m=K(a=.01,b0=.005,beta=0,v=1.,l=.45,C=.002,d=.2,c=.17,z=0.)
    print('N at',[(e,round(m.N(e),5)) for e in (.01,.0243,.05,.0868,.12)],'maxF/a %.4f'%maxF(m,3.))
elif w=='d4':
    m=K(**D4);print('reduced',reduced(m,.6,600.,.005))
    for tau,dt in ((.01,.0025),(.004,.0005)): print('books',tau,dt,books(m,.6,100.,tau,dt))
    print('between',-m.Pi(m.eC),m.C-m.eC)
elif w=='kill':
    m=K(**D4)
    for q in (.2,.225,.232,.26): print('q',q,reduced(m,.6,600.,.005,q=q))
    for R in (8,12,12.8,13.1,14): print('R',R,reduced(m,.6,600.,.005,R=R))
elif w=='new':
    # second word: 'clip' a price below the value wins as many as the value does; 'neg' it wins fewer
    m=K(**D4);m.neg=sys.argv[2]=='neg';mu=float(sys.argv[3])
    for kap in map(float,sys.argv[4:]): print(sys.argv[2],mu,kap,books(m,.6,150.,.004,.002,mu,kap))
