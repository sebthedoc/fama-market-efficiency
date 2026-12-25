"""Checks for the theorems of the text (RK4, many cases side by side, fixed seed). b(e)=b0+beta*min(e,v), cut at 0, new units per unit of demand n(e)=mu*(1+sig*e) (cut at 0).
State B, z, u = ln w + L*max(e,e0). No correctors: u=-1e6.   usage: theorems.py 1|2|3|4"""
import numpy as np,sys
np.seterr(all='ignore')
def solve(B,z,u,p):
    h=p['v']*B-p['lam']*(z-1); e0,L=p['k']/p['y'],p['L']; room=np.maximum(h-e0,0); lw0=u-L*e0
    # full stake X=Lw: ln X - L*X = u + ln L - L*h; Newton in q=ln X (needs L*X<1)
    c=u+np.log(L)-L*h; q=np.minimum(c,0)
    for _ in range(9): X=np.minimum(np.exp(q),.999/L); q=q-(q-L*X-c)/(1-L*X); q=np.minimum(q,np.log(.999/L))
    pinned=np.log(L)+lw0>=np.log(room); x=np.where(h<=e0,0,np.where(pinned,room,np.exp(q))); return h-x,x
def rate(S,p):
    B,z,u=S; e,x=solve(B,z,u,p); b=p['b0']+p['beta']*np.clip(e,-p['b0']/np.maximum(p['beta'],1e-9),p['v']); mu=p['mu']
    dz=z*mu*p['sig']*e if p.get('prop') else mu*np.maximum(1+p['sig']*e,0)-mu*z
    return np.array([B*(b*(1-B)-p['a']),dz,p['L']*p['y']*np.maximum(e-e0f(p),0)-p['om']])
e0f=lambda p:p['k']/p['y']
def run(S,p,T,h,tail):
    S=np.array(S,float); N=int(T/h); lo=np.full(S.shape[1],9.);hi=-lo;av=0*lo;c=0
    for i in range(N):
        a=rate(S,p);b=rate(S+h/2*a,p);d=rate(S+h/2*b,p);f=rate(S+h*d,p);S=S+h/6*(a+2*b+2*d+f)
        if i>=N*(1-tail) and i%4==0: e,_=solve(*S,p);lo=np.minimum(lo,e);hi=np.maximum(hi,e);av+=e;c+=1
    return S,lo,hi,av/c
P=lambda **k:dict(dict(a=1.,b0=.5,beta=4.,v=1.,lam=.5,sig=0.,mu=.3,k=.03,y=.1,L=.4,om=0.),**k)
def start(B,w,p):
    z=1+0*B;h=p['v']*B;e0=e0f(p);x=np.minimum(np.maximum(h-e0,0),p['L']*w); return [B,z,np.maximum(np.log(w),-1e6)+p['L']*np.maximum(h-x,e0)]
which=sys.argv[1]; rng=np.random.default_rng(1)
if which=='1':
    print("1. fixed units, lasting money: b0=.5 beta=4 a=1 v=1, y=.3 L=.8, roots e1=.1798 e2=.6952. Error at the end for (B0,W)=")
    B0=[.15,.21,.21,.6,.6,.6,.6];W=[.01,.01,10,1e-4,.01,10,0];E=[.1,.17,.19,.3,.8]; print("            ",list(zip(B0,W)))
    B,E0=np.tile(B0,5),np.repeat(E,7); p=P(k=.3*E0,y=.3,L=.8); S,lo,hi,av=run(start(B,np.tile(W,5),p),p,600,.1,.02)
    for i in range(5): print("  k/y=%.2f"%E[i],np.round(hi[7*i:7*i+7],4))
if which=='2':
    n=200; beta,ec,y=rng.uniform(1,4,n),rng.uniform(.03,.3,n),rng.uniform(.05,1.5,n); L=.9; om=.3*ec*y*L; p=P(b0=1.05,beta=beta,y=y,L=L,om=om,k=ec*y-om/L)
    b=1.05+beta*ec;B=1-1/b;x=B-ec;R=beta*(b-1)/b**2;rhs=(1-L*x)*(b-1)+L*x*y; ok=(x>.01)&(abs(R-rhs)>.03)
    S,lo,hi,av=run(start(B+.002,np.maximum(x,.01)/L,p),p,900,.1,.6); steady=hi-lo<.002
    print("2. money that drains, fixed units, b0=1.05, L=.9: border R<(1-Lx)(b-a)+Lx*y against the motion near the level"); print("  cases",ok.sum()," steady and predicted steady",(ok&steady&(R<rhs)).sum()," swings and predicted swings",(ok&~steady&(R>rhs)).sum()," disagree",(ok&(steady!=(R<rhs))).sum())
    print("  swinging: largest |mean of e - level|",np.round(abs(av-ec)[ok&~steady].max(),4))
    bad=ok&(steady!=(R<rhs)); print('  the cases that disagree: R - right side',np.round((R-rhs)[bad],3),' swing',np.round((hi-lo)[bad],4))
    for i in np.flatnonzero(ok)[:10]: print("  beta %.2f level %.3f y %.2f | R %.3f right side %.3f | e from %.4f to %.4f, mean %.4f"%(beta[i],ec[i],y[i],R[i],rhs[i],lo[i],hi[i],av[i]))
if which=='3':
    print("3. making in proportion to the stock (b0=1.05 beta=3 lam=.5 mu*sig=.05), no correctors: units outrun demand at every e>0")
    p=P(b0=1.05,beta=3.,mu=1.,sig=.05,prop=True); S,lo,hi,av=run([[.1,.05],[1,1.09],[-1e6]*2],p,3000,.1,.3); print("  errors at the end: from %s to %s, mean %s"%(np.round(lo,4),np.round(hi,4),np.round(av,5)))
if which=='4':
    m=400;s=6; f=lambda lo,hi:np.repeat(rng.uniform(lo,hi,m),s); b0=f(0,1.3);beta=f(0,8);sig=f(0,3);lam=f(.2,1);mu=f(.1,2);y=f(.1,1);ec=f(.05,1);L=.45;om=f(0,1)*(rng.random(m)<.5).repeat(s)*ec*y*L
    p=P(b0=b0,beta=beta,sig=sig,lam=lam,mu=mu,y=y,L=L,om=om,k=ec*y-om/L); g=np.linspace(1e-4,1,2000)[:,None]*ec
    F=(b0+beta*g)*(1-g*(1+lam*sig)); M=F.max(0); B=np.tile([.02,.1,.3,.5,.7,.95],m)
    i=np.array([np.flatnonzero(F[:,j]>=1)[-1] if (F[:,j]>=1).any() else 0 for j in range(m*s)]); es=g[i,np.arange(m*s)]; Bs=np.maximum(1-1/(b0+beta*es),.02); st=start(B,10**rng.uniform(-3,1,m*s),p)
    k=np.arange(m*s)%s==s-1; zs=1+sig*es; xs=np.maximum(Bs-lam*(zs-1)-es,1e-6); us=np.log(np.where(om>0,1,1.5)*xs/L)+L*np.maximum(es,e0f(p)); st=[np.where(k,q,o) for q,o in zip((Bs,zs,us),st)]   # last start: the steady motion of the proof
    S,lo,hi,av=run(st,p,400,.08,.1); al=(S[0]>1e-3).reshape(m,s); last=al.any(1); free=al[:,:-1].any(1); M=M[::s]; b=b0[::s]; clear=abs(M-1)>.04
    print("4. Theorem 1 on",clear.sum(),"random sets of figures (supply answer, wear, money lasting or draining), 5 random starts and the steady motion")
    for nm,q in (("b0>a",clear&(b>1)),("b0<a, max F>a",clear&(b<1)&(M>1)),("max F<a",clear&(M<1))): print("  %-14s sets %d | an error lasts from a random start %d, only from the steady motion %d, from none %d"%(nm,q.sum(),(q&free).sum(),(q&last&~free).sum(),(q&~last).sum()))
