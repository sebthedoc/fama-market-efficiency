from debt import *
import sys
def mF(m): return max(m.F(e) for e in [4*i/3000 for i in range(1,3001)]+[m.eC,m.eC*1.0001])
def loop(m,B,e,T,dt,R=0.,start_away=0.):
    """as reduced(), with lenders who stay away R years after a loss. returns state, jumps, lenders' losses, mean e"""
    t=0.;pi=m.Pi(e);high=e>m.eC;eb=m.eb();top=m.Pi(eb);bot=m.Pi(m.eC);away=0.;ups=wip=0;loss=0.;se=0.;last=0.;k0=lambda e:e*((1+e)+(m.c*(1+e)-m.d)/m.a);mx=0.
    s4=m.eC-(0.)
    while t<T:
        dB=B*(m.b(e)*(1-B)-m.a);lam=k0(e) if t<away else m.Lam(e)
        pi+=dt*(m.v*dB+m.a*(m.v*B-lam));B+=dt*dB;t+=dt
        if t<away: pi=max(pi,0.);e=-1+math.sqrt(1+2*pi);high=False
        else:
            if not high:
                pi=max(pi,0.)
                if pi>=top: high=True;ups+=1
            elif pi<=bot:
                high=False
                if pi<0: loss-=pi;pi=0.;wip+=1;away=t+R
            if t<away: e=0.
            elif high: e=-1+math.sqrt(max(0,(1+m.eC)**2+2*(pi-bot)))
            else:
                q=1-2*m.l;p1=1-m.l;e=(-p1+math.sqrt(max(0.,p1*p1+2*q*pi)))/q
        se+=e*dt
        if B<1e-4: return 'dies',t,ups,wip,loss/t,se/t
    return 'lasts',t,ups,wip,loss/t,se/t
if __name__=='__main__':
    r=random.Random(int(sys.argv[1]));n=0;kind={};keep=[]
    lowa=sys.argv[2]=='lowa'
    while n<350:
        a=r.uniform(.02,.1) if lowa else r.uniform(.1,1);m=M(a=a,v=r.uniform(.1,1.5),b0=a*r.uniform(0,.95),beta=a*r.uniform(1,40),sat=r.choice([0,0,.5,1.5,4]),l=r.uniform(.51,.92),d=r.uniform(.02,.06),c=r.uniform(.005,.03),z=r.uniform(0,.02),C=r.uniform(.02,1.5))
        if not m.fold: continue
        if m.Lam(m.eb())<=0: continue
        f=mF(m)/m.a
        if not .6<f<.99: continue
        n+=1;los='break with loss' if m.Pi(m.eC)<0 else 'break without loss'
        x=loop(m,.9,m.eb()*.9,80/m.a,.01/m.a);y='lasts' if x[0]=='lasts' and x[2]>3 else x[0] if x[0]=='dies' else 'at rest?'
        kind[(los,y)]=kind.get((los,y),0)+1
        if y=='lasts': keep.append((m,f,los,x))
    print(sys.argv[2],kind)
    for q in('break with loss','break without loss'):
        K=[k for k in keep if k[2]==q]
        for m,f,lo,x in K[:3]:
            Rs=[R for R in(0,.5,1,2,4,8) if loop(m,.9,m.eb()*.9,80/m.a,.01/m.a,R)[0]=='lasts']
            print(' ',q,'F/a %.2f jumps %d mean e %.2f loss/yr %.3f'%(f,x[2],x[5],x[4]),'lasts with absence',Rs,{k:round(v,3) for k,v in m.__dict__.items() if k in('a','v','b0','beta','sat','l','d','c','z','C')},'eb %.2f eC %.2f'%(m.eb(),m.eC))
        if K and not lowa:
            m,f,lo,x=K[0];st,t,o=books(m,.9,m.eb()*.9,12/m.a,.01,.0025);j=sum(1 for i in range(1,len(o)) if o[i][2]>m.eC>=o[i-1][2]);print('   books (12/a years): B at end %.2f, passes e_C upward %d times; reduced rule %d'%(o[-1][1],j,loop(m,.9,m.eb()*.9,12/m.a,.0025)[2]))
