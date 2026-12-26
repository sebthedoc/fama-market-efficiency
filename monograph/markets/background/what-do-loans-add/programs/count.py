from debt import *
import sys
def sim(m,B,e,T,dt,l0=False):
    """general reduced rule; l0: the same market without loans. outcome, last e, jumps"""
    t=0.;k0=lambda e:e*((1+e)+(m.c*(1+e)-m.d)/m.a);p1=1-m.l;q=1-2*m.l
    pc=m.Pi(m.eC);fold=m.fold and not l0;top=m.Pi(m.eb()) if fold else pc
    pi=(e+e*e/2) if l0 else m.Pi(e);high=e>m.eC;ups=0;es=[]
    while t<T:
        dB=B*(m.b(e)*(1-B)-m.a);pi+=dt*(m.v*dB+m.a*(m.v*B-(k0(e) if l0 else m.Lam(e))));B+=dt*dB;t+=dt
        if l0: pi=max(pi,0.);e=-1+math.sqrt(1+2*pi)
        else:
            if not high:
                pi=max(pi,0.)
                if pi>=top: high=True;ups+=fold
            elif pi<=pc:
                high=False;pi=max(pi,0.)
            e=-1+math.sqrt(max(0,(1+m.eC)**2+2*(pi-pc))) if high else (-p1+math.sqrt(max(0.,p1*p1+2*q*pi)))/q
        if B<1e-3 : return 'dies',0.,ups
        es.append(e)
    if B<.01 and es[-1]<.005: return 'dies',0.,ups
    n=len(es)//5;return ('cycles' if ups>3 and max(es[-n:])>m.eb()*1.3 and min(es[-n:])<m.eb() else 'stays'),sum(es[-n:])/n,ups
if __name__=='__main__':
    r=random.Random(int(sys.argv[1]));lo,hi,a0,a1=map(float,sys.argv[2:6]);c={};n=0;Ls=[]
    while n<330:
        a=r.uniform(a0,a1);l=r.uniform(lo,hi)
        m=M(a=a,v=r.uniform(.1,1.5),b0=a*r.uniform(0,.95),beta=a*r.uniform(1,30),sat=r.choice([0,.5,1.5,4]),l=l,d=r.uniform(.02,.06),c=r.uniform(.005,.03),z=r.uniform(0,.02),C=r.uniform(.02,1.5))
        g=[3*i/600 for i in range(1,600)];F0=max(m.b(e)*(1-e*((1+e)+(m.c*(1+e)-m.d)/a)/m.v) for e in g)
        if m.Lam(.01)<=0 or not .5<F0/a<1.8: continue
        n+=1;s0=max(sim(m,B,e,60/a,.02/a,True)[0]!='dies' for B,e in((.8,.3),(.8,1.)))
        S=[sim(m,B,e,60/a,.02/a) for B,e in((.8,.3),(.8,1.))];o='cycles' if any(x[0]=='cycles' for x in S) else 'stays' if any(x[0]=='stays' for x in S) else 'dies'
        k=('without loans '+('lasts' if s0 else 'dies'),'with loans '+o);c[k]=c.get(k,0)+1
        if o=='cycles': Ls.append(l)
    print(f'loan share {lo}-{hi}, a {a0}-{a1}:',dict(sorted(c.items())),'cycles: smallest l %.2f'%min(Ls) if Ls else '')
