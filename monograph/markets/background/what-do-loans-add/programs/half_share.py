"""Is half the price a safe loan share when units answer, or when correctors hold a stake?
Books of cash, debt and units for many markets at once (none of N, Pi is used in them). Time in units of 1/a.
Every market drawn has l <= 1/2, b(0) < a, a + c >= d and (T_D) failing by 0.5 to 20 per cent. Who still has belief at the end?"""
import numpy as np,sys
np.seterr(all='ignore')
case,seed,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);r=np.random.default_rng(seed)
U=r.uniform
def draw(N):
    q=dict(a=np.ones(N),d=U(0,.5,N),c=U(0,1.,N),z=U(0,.3,N),v=np.exp(U(-3,2,N)),b0=U(.02,.9,N),l=U(.3,.5,N),
      kind=r.integers(0,2,N),mid=np.exp(U(-3,.7,N)),wid=np.exp(U(-3,0,N)),
      kap=np.exp(U(-2,2,N)) if case in('units','both') else np.zeros(N),mu=np.exp(U(-4,1.5,N)),
      e0=np.exp(U(-3.5,.5,N)) if case in('corr','both') else np.full(N,1e9),y=np.exp(U(-2,1,N)),L=np.exp(U(-2,1,N)),om=np.where(U(0,1,N)<.5,0,np.exp(U(-4,0,N))))
    q['l']=np.where(U(0,1,N)<.4,.5,q['l']);q['wid']*=q['mid'];return q
def b(q,e,h): 
    lin=q['b0']+h*e/(1+np.maximum(e,0)*q['wid']);s=1/(1+np.exp(-np.clip((e-q['mid'])/q['wid']*4,-50,50)));s0=1/(1+np.exp(np.clip(4*q['mid']/q['wid'],-50,50)))
    return np.maximum(0,np.where(q['kind']==0,lin,q['b0']+h*(s-s0)))
q=draw(n);q['g']=q['d']+q['z'];ec=np.where(q['e0']<1e8,q['e0']+q['om']/(q['L']*q['y']),1e9)
grid=np.linspace(.002,1,1500)[:,None]*np.minimum(ec,4*np.maximum(1,q['v']))
P=1+grid;Uu=(1+q['kap'])*grid;N=P*Uu+(q['c']*P-q['d'])*Uu-(1-q['g'])*q['l']*P*Uu
br=1-N/q['v'];h=np.full(n,1e-6);hi=np.full(n,1e5);tgt=U(.8,.97,n)
for _ in range(60):
    m=np.sqrt(h*hi);F=(b(q,grid,m)*br).max(0);h=np.where(F<tgt,m,h);hi=np.where(F<tgt,hi,m)
bmax=b(q,grid[-1],h);ok=(q['c']+1>=q['d'])&(h<9e4)&(N.min(0)>0)&(bmax<12)&(q['L']*q['v']<20)
q={k:x[ok] for k,x in q.items()};h=h[ok];n=ok.sum();tgt=tgt[ok]
def fineF(q,h,ec):
    m=[]
    for i in range(len(h)):
        o={k:x[i] for k,x in q.items()};g=np.linspace(1e-4,1,40001)*min(ec[i],4*max(1,o['v']));P=1+g;u=(1+o['kap'])*g
        N=P*u+(o['c']*P-o['d'])*u-(1-o['g'])*o['l']*P*u;m.append((b(o,g,h[i])*(1-N/o['v'])).max())
    return np.array(m)
def run(q,h,T,B,e,s,w,dt=.002,tau=.02):
    n=len(h);Pv=1+e;x=np.zeros(n);u=e+s+x;Db=q['l']*Pv*u;E=(1+e)*u-Db;brk=np.zeros(n);l=q['l'];ups=np.zeros(n);last=B.copy()
    C=q.get('C',1e9)
    for i in range(int(T/dt)):
        bb=b(q,e,h);E1=E*(1-dt)+q['v']*B*bb*(1-B)*dt+u*(q['d']-q['c']*(1+e))*dt-q['g']*Db*dt
        B=np.clip(B+dt*B*(bb*(1-B)-1),0,1);Pv=Pv+dt*(1+e-Pv)/tau;s=s+dt*q['mu']*(q['kap']*e-s)
        xt=q['L']*w*np.clip((e-q['e0'])/(.05*q['e0']),0,1);ga=q['L']*w/(.05*q['e0'])*((e>.98*q['e0'])&(e<1.07*q['e0']));xn=x+(xt-x)*(dt/.005)/(1+dt/.005*(1+ga));k=s+xn
        W=1+k-u-l*Pv;Q=k-l*Pv*k+u*e-E1;R=W*W-4*Q;en=(-W+np.sqrt(np.maximum(R,0)))/2
        wipe=(R<0)|(en<-k);en=np.where(wipe,-k,en);brk+=wipe&(u>1e-6)
        w=np.maximum(0,w+x*(q['y']*(e-q['e0']))*dt-x*(en-e)-q['om']*w*dt);x=xn
        E=np.where(wipe,0,np.maximum(0,E1+u*(en-e)));ups+=(en-e)>.02;e=en;u=np.where(wipe,0,e+s+x);Db=(1+e)*u-E;Pv=np.where(wipe,1+e,Pv)
    return B,e,s,w,brk,ups
B0=U(.3,1,n);f=np.minimum(U(.1,1.,n)*q['v'],3.);e=(-1+np.sqrt(1+4*f))/2
st=[B0,e,np.zeros(n),np.exp(U(-4,0,n))];tot=n;t=0;ec=ec[ok]
if case=='corr': np.savez('hs_draw.npz',B=st[0],e=st[1],w=st[3],h=h,ec=ec,**q)      # every market drawn, for ideal.py
if len(sys.argv)>4: sys.exit()
for T in [5]*4+[10]*4+[30]*8:
    o=run(q,h,T,*st);k=o[0]>1e-3;st=[x[k] for x in o[:4]];q={a:x[k] for a,x in q.items()};h=h[k];tgt=tgt[k];ec=ec[k];brk=o[4][k];ups=o[5][k];t+=T
    if not k.any(): break
al=len(h);good=fineF(q,h,ec)<.99 if al else np.zeros(0,bool)
print(case,'markets',tot,'alive after',t,'years x a:',al,'of them with (T_D) failing on a grid of 40,000:',good.sum(),flush=True)
for i in np.where(good)[0][:7]: print('  B %.3f e %.3f s %.3f w %.3g; last 30: sudden breaks %d quick rises %d'%(*[x[i] for x in st],brk[i],ups[i]),{k:round(float(x[i]),4) for k,x in q.items() if k!='a'},'h %.5g'%h[i])
