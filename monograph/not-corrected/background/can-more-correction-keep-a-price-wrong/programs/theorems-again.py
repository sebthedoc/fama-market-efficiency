# independent integrator: state B,z,u ; x solved by bisection
import numpy as np,sys
np.seterr(all='ignore'); a=1.;v=1.
def ex(B,z,u,p):
    h=v*B-p['lam']*(z-1); e0=p['k']/p['y'];L=p['L']; room=np.maximum(h-e0,0)
    lo=np.zeros_like(h);hi=np.minimum(room,1/L)
    # x = L w , w=exp(u-L e), e=h-x : g(x)=ln x - L x - (ln L+u-L h) rising on Lx<1
    c=np.log(L)+u-L*h
    if p['k'] is not None and np.all(p['k']>=1e3): return h,0*h
    q=np.minimum(c,np.log(1/L))
    for _ in range(8):   # concave rising function, Newton from the left is monotone
        X=np.exp(q); q=np.minimum(q-(q-L*X-c)/np.maximum(1-L*X,1e-6),np.log(1/L))
    x=np.where(room>0,np.minimum(np.exp(q),room),0); return h-x,x
def f(S,p):
    e,x=ex(*S,p); b=np.maximum(p['b0']+p['beta']*np.minimum(e,v),0)
    return np.array([S[0]*(b*(1-S[0])-a),p['mu']*(np.maximum(1+p['sig']*e,0)-S[1]),p['L']*p['y']*np.maximum(e-p['k']/p['y'],0)-p['om']])
def run(S,p,T,h):
    S=np.array(S,float);lo=np.full(S.shape[1],9.);hi=-lo;n=int(T/h)
    for i in range(n):
        q=f(S,p);r=f(S+h/2*q,p);s=f(S+h/2*r,p);t=f(S+h*s,p);S=S+h/6*(q+2*r+2*s+t)
        if i>.8*n: e=ex(*S,p)[0];lo=np.minimum(lo,e);hi=np.maximum(hi,e)
    return S,lo,hi
w=sys.argv[1];rng=np.random.default_rng(5)
def none(**k): return dict(dict(b0=.5,beta=6.,lam=.5,sig=1.,mu=.02,k=1e3,y=1.,L=.4,om=0.),**k)
if w=='A':
    for beta,sig,mu in [(6,1,.3),(6,1,.02),(8,2,.02),(8,2,.1),(8,3,.02),(8,3,.1),(8,3,.2)]:
        r=.5*sig;e=np.roots([-beta*(1+r),beta-.5*(1+r),.5-1]);e2=max(e.real);b=.5+beta*e2;B2=1-1/b
        F=(beta+.5*(1+r))**2/(4*beta*(1+r)); tr=beta*(b-1)/b**2-(b-1)-mu*(1+r)
        G,Z=np.meshgrid(np.linspace(.02,.98,25),np.linspace(.3,1+sig,25));p=none(beta=beta,sig=sig,mu=mu)
        S0=[np.r_[G.ravel(),B2+1e-3,B2],np.r_[Z.ravel(),1+sig*e2,1+sig*e2],np.full(G.size+2,-1e3)]
        S,lo,hi=run(S0,p,30/mu if mu<.1 else 400,.1)
        print(beta,sig,mu,'maxF %.3f e2 %.3f trace %.4f'%(F,e2,tr),'survive',(S[0]>1e-3)[:-2].sum(),'of',G.size,'| from B2+.001:',S[0][-2],'exact',S[0][-1],'range',lo[S[0]>1e-3].min(initial=9),hi.max())
if w=='B':
    for b0,beta,ec,y,L,fr in [(.9,5,.1,.3,.9,.3),(.7,5,.1,.3,.9,.3),(.5,6,.15,.3,.9,.3),(.5,6,.15,.3,.9,.05),(.5,4,.25,.3,.9,.3),(.5,4,.25,1.,.9,.3)]:
        om=fr*ec*y*L;p=none(b0=b0,beta=beta,sig=0,mu=.3,L=L,y=y,om=om,k=ec*y-om/L)
        b=b0+beta*ec;B=1-1/b;x=B-ec;R=beta*(b-1)/b**2;rhs=(1-L*x)*(b-1)+L*x*y
        G,Wl=np.meshgrid(np.linspace(.05,.97,25),np.linspace(-6,1,20));G=G.ravel();Wl=Wl.ravel();h=G;e0=p['k']/y
        xx=np.minimum(np.maximum(h-e0,0),L*np.exp(Wl));u=Wl+L*np.maximum(h-xx,e0)
        S,lo,hi=run([np.r_[G,B+1e-3],np.ones(G.size+1),np.r_[u,np.log(x/L)+L*ec]],p,800,.2)
        print(b0,beta,ec,y,fr,'F(ec) %.3f R %.3f rhs %.3f'%(b*(1-ec),R,rhs),'survive',(S[0]>1e-3)[:-1].sum(),'of',G.size,'near level',S[0][-1])
if w=='C':
    m=500;s=8;U=lambda l,h:np.repeat(rng.uniform(l,h,m),s)
    b0=U(0,.95)*(U(0,1)>.3);beta=U(2,14);sig=U(0,6);lam=U(.1,1);mu=np.exp(U(-4,1));y=np.exp(U(-3,1));ec=U(.02,.4);L=.48;om=U(.05,1)*ec*y*L
    p=dict(b0=b0,beta=beta,sig=sig,lam=lam,mu=mu,y=y,L=L,om=om,k=ec*y-om/L);g=np.linspace(0,1,800)[:,None]*ec
    F=((b0+beta*g)*(1-g*(1+lam*sig))).max(0);ok=F<.97
    S,lo,hi=run([U(0,1)*0+rng.uniform(.05,.97,m*s),rng.uniform(.2,2,m*s),rng.uniform(-6,1,m*s)],p,400,.16)
    sv=ok&(S[0]>1e-3);print('F<a sets',ok.reshape(m,s)[:,0].sum(),'survivors',sv.sum());i=np.flatnonzero(sv)[:12]
    for j in i:print({k:round(float(np.broadcast_to(q,F.shape)[j]),4) for k,q in p.items()},'maxF',F[j],'B',S[0][j],'e',lo[j],hi[j])
if w=='D':
    S,lo,hi=run([[.1,.5],[1,1],[-3,0]],none(b0=1.5,beta=2,k=0.,y=.3,sig=0,mu=.3),3000,.1);print('k=0 om=0 b0>a: B',S[0],'e',lo,hi)
