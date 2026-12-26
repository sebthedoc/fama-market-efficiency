import math,random
class M:
    def __init__(s,**k): s.__dict__.update(k); s.g=s.d+s.z; s.th=1-s.g/s.a; s.fold=s.l>.5 and (s.C is None or s.C>s.l*(1+s.eb())*s.eb()); s.eC=1e9 if s.C is None else (-1+math.sqrt(1+4*s.C/s.l))/2 if s.l>0 else 0.
    def b(s,e): return s.b0+s.beta*max(e,0.)/(1+s.sat*max(e,0.))
    def eb(s): return (1-s.l)/(2*s.l-1)
    def D(s,e): return s.l*(1+e)*e if e<=s.eC else s.C
    def Lam(s,e): return e*((1+e)+(s.c*(1+e)-s.d)/s.a)-s.th*s.D(e)
    def Pi(s,e):
        f=lambda x:(1-s.l)*x+(1-2*s.l)*x*x/2
        return f(e) if e<=s.eC else f(s.eC)+(e-s.eC)+(e*e-s.eC**2)/2
    def dPi(s,e): return (1-s.l)+(1-2*s.l)*e if e<=s.eC else 1+e
    def F(s,e): return s.b(e)*(1-s.Lam(e)/s.v)
    def maxF(s,hi=6.,n=1500): return max(s.F(hi*i/n) for i in range(1,n+1))
def solve(f,y,lo,hi):
    for _ in range(60):
        m=(lo+hi)/2
        if f(m)<y: lo=m
        else: hi=m
    return (lo+hi)/2
def reduced(m,B,e,T=400.,dt=.01):
    """state (B, Pi). Jumps at the folds: same Pi, same B."""
    t=0.;ups=downs=0;hist=[];pi=m.Pi(e);high=e>m.eC;eb=m.eb() if m.fold else None
    if m.fold: top=m.Pi(eb);bot=m.Pi(m.eC)
    while t<T:
        dB=B*(m.b(e)*(1-B)-m.a);pi+=dt*(m.v*dB+m.a*(m.v*B-m.Lam(e)));B+=dt*dB;t+=dt;pi=pi if high else max(pi,0.)
        if m.fold:
            if not high and pi>=top:
                if m.C is None: return 'no height',t,ups,downs,hist
                high=True;ups+=1
            elif high and pi<=bot:
                high=False;downs+=1
                if pi<0: pi=0.;wiped=1
            e=solve(m.Pi,pi,m.eC,50.) if high else solve(m.Pi,pi,0.,eb)
        else: e=solve(m.Pi,pi,0.,50.)
        hist.append((t,B,e))
        if B<1e-4: return 'dies',t,ups,downs,hist
    return 'lasts',t,ups,downs,hist
def books(m,B,e,T,tau,dt,rec=None):
    """cash, debt, units; lenders value at a price that lags by tau; nothing of Lam or Pi is used"""
    Pv=1+e;U=e;Db=min(m.l*Pv*U,m.C if m.C is not None else 1e9);E=(1+e)*U-Db;t=0.;out=[]
    while t<T:
        inn=m.v*B*m.b(e)*(1-B)*dt
        E1=E*(1-m.a*dt)+inn+U*(m.d-m.c*(1+e))*dt-(m.g)*Db*dt
        B+=dt*B*(m.b(e)*(1-B)-m.a);Pv+=dt*((1+e)-Pv)/tau
        # clearing: (1+x)x - loan = E1 + U (x-e)
        cap=m.C if m.C is not None else 1e9
        f=lambda x:(1+x)*x-min(m.l*Pv*x,cap)-U*(x-e)-E1
        # two clearing prices are possible: the upper one is the one near which the price stands
        cand=[max(0.,(U+m.l*Pv-1)/2),max(0.,(U-1)/2)];lo=min(cand,key=f)
        if f(lo)>0: x=0.
        else: x=solve(f,0.,lo,60.)
        if f(lo)>0: E1=0.;U=0.
        E=max(0.,E1+U*(x-e));e=x;U=x;Db=(1+x)*x-E;t+=dt;out.append((t,B,e))
        if e>40: return 'no height',t,out
    return 'end',t,out
