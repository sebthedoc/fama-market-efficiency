"""Stationary belief law, V, Pi, r of the two-state game: discrete policies (file from ts3) and the continuous candidate."""
import numpy as np, sys, ct2
kap=float(sys.argv[1]) if len(sys.argv)>1 else .2**.5; m=2**.5; a=.25
def disc(f,h,NQ=161):
    d=np.loadtxt(f); d=d[d[:,0]==d[-1,0]]; l=d[:,1]; xp=d[:,2]*h; xm=d[:,3]*h; s=h**.5; eps=.5*(1-np.exp(-a*h))
    L=np.linspace(l[0],l[-1],1201); A=np.maximum(np.interp(L,l,xp),0); B=np.minimum(np.interp(L,l,xm),0); p=1/(1+np.exp(-L)); dl=L[1]-L[0]
    z=np.linspace(-6.5,6.5,NQ); w=np.exp(-z*z/2); w/=w.sum(); T=np.zeros((len(L),len(L))); V=np.zeros(len(L)); Pi=np.zeros(len(L))
    for X,pr,vv in ((A,p,m),(B,1-p,-m)):
        Lp=L[:,None]+((A-B)/s**2)[:,None]*(X[:,None]+s*z-((A+B)/2)[:,None]); P=m*np.tanh(Lp/2)
        V+=pr*((vv-P)**2@w); Pi+=pr*(X*((vv-P)@w)-kap*abs(X))
        q=1/(1+np.exp(-Lp)); q=eps+(1-2*eps)*q; Ln=np.clip(np.log(q/(1-q)),L[0],L[-1]-1e-9); t=(Ln-L[0])/dl; i=t.astype(int); t-=i
        rows=np.repeat(np.arange(len(L)),NQ); W=(pr[:,None]*w).ravel()
        np.add.at(T,(rows,i.ravel()),W*(1-t).ravel()); np.add.at(T,(rows,i.ravel()+1),W*t.ravel())
    M=T.T-np.eye(len(L)); M[-1]=1; b=np.zeros(len(L)); b[-1]=1; nu=np.linalg.solve(M,b)
    lam=2*m*p*(1-p)*(A-B)/s**2; R=(p*A-(1-p)*B)/h
    return nu@V,nu@Pi/h,(nu@(lam*R))/((nu@lam)*(nu@R)),nu@lam,nu@R,2-nu@V, nu@(8*p*(1-p))
def cont():
    X=np.load("out/fb_root%s.npy"%(sys.argv[2] if len(sys.argv)>2 else "")); G,D0,rs=X; o,s,t=ct2.resid(X,kap,True); ps=1-rs*rs
    r=np.linspace(1e-3,rs,40001); gh,D,w=s.sol(r); g2=gh*r; p2=1-r*r; xm2=-g2/(p2*(1-p2)); xp2=0*r
    p1=np.linspace(.5,ps,20001); D1=t.sol(p1)[0]; Y=a*D1/(2*(m-kap)); g1=(G-m*(1-2*p1)*Y)/m; Dp=-2*(m-kap)/g1; gp=(2*Y*m-m*(1-2*p1)*a*Dp/(2*(m-kap)))/m
    xh=Y-.5*gp+(a/2)*(1-2*p1)/g1; xp1=xh+g1/p1; xm1=xh-g1/(1-p1)
    p=np.concatenate([p1,p2[::-1]]); g=np.concatenate([g1,g2[::-1]]); xp=np.concatenate([xp1,xp2]); xm=np.concatenate([xm1,xm2[::-1]])
    # stationary density n ~ g^-2 exp(int a(1-2p)/g^2); integrate over half by symmetry
    I=a*(1-2*p)/g**2; ex=np.concatenate([[0],np.cumsum(.5*(I[1:]+I[:-1])*np.diff(p))]); n=np.exp(ex)/g**2
    # the cell 0<r<1e-3 carries mass n(p)*2r*r0 to leading order (n ~ 1/r there)
    q=lambda f:np.sum(.5*(f[1:]*n[1:]+f[:-1]*n[:-1])*np.diff(p))+f[-1]*n[-1]*2*r[0]*r[0]; Z=q(1+0*p); E=lambda f:q(f)/Z
    lam=2*m*g; R=p*xp-(1-p)*xm; pay=p*(xp*2*m*(1-p)-kap*xp)+(1-p)*(-xm*2*m*p+kap*xm)
    V=E(8*p*(1-p)); print("continuous candidate: V=%.5f Pi(from law)=%.6f Gamma=%.6f r=%.5f Elam=%.5f ER=%.5f  innov check E lam^2=%.5f vs 2a(2-V)=%.5f, min x+ in I %.4f"%(V,E(pay),G,E(lam*R)/(E(lam)*E(R)),E(lam),E(R),E(lam**2),2*a*(2-V),xp1.min()))
if __name__=="__main__":
    cont()
    sfx=sys.argv[2] if len(sys.argv)>2 else ""
    for f,h in (("out/stat3_h.25.txt",.25),("out/stat3_h.0625.txt",.0625),("out/stat3_h.015625.txt",.015625)):
        r=disc(f.replace(".txt",sfx+".txt"),h); print("h=%-9g V=%.5f Pi=%.5f r=%.5f Elam=%.5f ER=%.5f pre-trade var=%.5f"%(h,r[0],r[1],r[2],r[3],r[4],r[6]))
