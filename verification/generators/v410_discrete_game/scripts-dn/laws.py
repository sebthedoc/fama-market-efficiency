"""Free-boundary solution for every kap in (0,1): both regimes, public law, silence law, local-time identity."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve, brentq
from scipy.special import dawsn
eta0=brentq(lambda x:1-2*x*dawsn(x),.5,1.5,xtol=1e-15)
def run(k,G,d,T,te=None):
    def f(t,y):
        b=2/y[0]-k;P=G-y[2]/2; return [y[1],2/b**2*(P*y[1]+y[0]*(1-y[0]/2)),y[3],2/b**2*(P*y[3]+y[2])]
    return solve_ivp(f,[0,T],[1,0,-d,1],method='DOP853',rtol=1e-12,atol=1e-14,t_eval=te,max_step=T/50).y
def rA(X,k):
    G,d,T=np.exp(X); y=run(k,G,d,T)[:,-1]; c=1-k;b=2/y[0]-k;e=-y[2]/2/c; return [(b*y[3]-2*c)/c,(2/y[0]-1-2*G*dawsn(e))/c,(b*y[1]/y[0]**2-G*(1-2*e*dawsn(e)))/c]
def rB(X,k):
    G,d,T=np.exp(X); y=run(k,G,d,T)[:,-1]; return [y[0]-2,y[2],y[3]-2]
def quadlaw(k,G,d,T,reg):
    c=1-k; t=T*np.linspace(1e-4,1,40001)**1.0; q,z,D,y=run(k,G,d,T,t); p=1/q; b=2/q-k; g=b*z/q**2; s=2*p-1; u=1-p
    # integrate in tau: dp=-g/b dtau; public drift -(s/2), silence drift -(s/2)+g^2/p
    s1=s[-1]
    I=lambda f:np.concatenate([[0],np.cumsum(.5*(f[1:]+f[:-1])*np.diff(t))])
    # log densities relative to value at p*, exponent int 2 drift/g^2 dp
    pub=I(s/(g*b)); pub-=pub[-1]; sil=I(s/(g*b)-2*g/(b*p)); sil-=sil[-1]   # increases toward p*
    npub=np.exp(pub)/g**2; nsil=np.exp(sil)/g**2
    w=g/b; J=lambda f,n:np.sum(.5*((f*n*w)[1:]+(f*n*w)[:-1])*np.diff(t))+(f*n*w)[0]*t[0]
    Zp,Zs=J(1+0*p,npub),J(1+0*p,nsil); P2=J(4*p*u,npub);Eg2=J(g*g,npub); pay=J(g*b/p,npub); lin=J(g/p,npub); lam=J(2*g,npub);lamR=J(2*g*g/p,npub)
    if reg=='A':
        e1=-D[-1]/2/c; e=np.linspace(0,e1,20001); Dw=dawsn(e); si=2*G*Dw; gi=G*(1-2*e*Dw); n=np.exp(e*e)/(2*gi); n*=(1/g[-1]**2)/n[-1]*1.0
        # density in eta const*exp(eta^2); density in p = that * d eta/dp, d eta/dp=1/g ; match p-density at p*
        nn=np.exp(e*e-e1*e1)/g[-1]   # p-density at p*: nn/g = 1/g*^2
        H=lambda f:np.sum(.5*((f*nn)[1:]+(f*nn)[:-1]))*(e[1]-e[0])
        Zp+=H(1+0*e);Zs+=H(1+0*e);P2+=H(1-si**2);Eg2+=H(gi**2);pay+=H(2*c*gi);lin+=H(2*gi);lam+=H(2*gi);lamR+=H(4*gi**2)
    V=P2/Zp; rR=(nsil*2*np.sqrt(u))[1]/(2*Zs)  # density of sqrt(u) at one end under silence (half mass Zs each side)
    # extrapolate to 0
    rr=(nsil*2*np.sqrt(u))[:2000]/(2*Zs); rR=np.polyval(np.polyfit(t[20:2000],rr[20:],3),0)
    return V,pay/Zp,lin/Zp,4*Eg2/Zp-2*(1-V),2**.5*(2-k)*rR/4,(lamR/Zp)/((lam/Zp)*(lin/Zp)),(2/q-k)*y
def main():
    U=np.loadtxt("out/up.txt");Dn=np.loadtxt("out/dn.txt"); T=np.vstack([Dn[::-1],U[1:]])
    kc=np.interp(0,-T[:,6],T[:,0]); s=lambda X:rA(X[:3],X[3])+[2/run(X[3],*np.exp(X[:3]))[0,-1]-1]
    i=np.argmin(abs(T[:,6])); X=fsolve(s,list(np.log(T[i,2:5]))+[T[i,0]],xtol=1e-12); kc=X[3]; print("eta0 %.12f kap_c %.10f, k_c/V0 %.10f Gam_c %.10f"%(eta0,kc,kc**2/2,np.exp(X[0])),max(map(abs,s(X))))
    print("kap c reg Gam Gam/(eta0 c) p* V/V0 pay-Gam innov localtime/Gam-1 r E|x| Fmax/(2-k)")
    def out(k,L,reg):
        G,d,t=np.exp(L); v=quadlaw(k,G,d,t,reg); y=run(k,G,d,t)[:,-1]; print("%.6f %.3e %s %.9f %.5f %.6f %.6f %.1e %.1e %.1e %.4f %.5f %.6f | V0-V/c %.4f Gam/c %.4f gam/g %.4f"%(k,1-k,reg,G,G/eta0/(1-k),1/y[0],v[0],v[1]-G,v[3],v[4]/G-1,v[5],v[2],v[6].max()/(2-k),(1-v[0])/(1-k),G/(1-k),G/((2/y[0]-k)*y[1]/y[0]**2)),flush=True)
    for k in [1e-5,1e-4,1e-3,.01,.03,.1,.2,.1**.5,.4,.5,.6,.7,.75]:
        j=np.argmin(abs(np.log(T[:,0]/k))) if k<.5 else np.argmin(abs(T[:,0]-k)); L=fsolve(rA,np.log(T[j,2:5]),args=(k,),xtol=1e-13); out(k,L,'A')
    L=np.array(X[:3]); lc=np.log(1-kc); Lp=None; targets=[.2,.1,.05,.02,.01,.003,.001,3e-4,1e-4]; l=lc; 
    for c in [1-.81]+targets:
        n=max(1,int(np.ceil((l-np.log(c))/.12))); 
        for lk in np.linspace(l,np.log(c),n+1)[1:]:
            L0=L if Lp is None else L+(L-Lp)*(lk-l)/(l-lpv) ; k=1-np.exp(lk); N=fsolve(rB,L0,args=(k,),xtol=1e-13); Lp,lpv=L,l; L,l=N,lk
        if c<1-kc: out(1-c,L,'B')
    e=np.linspace(0,eta0,200001); w=np.exp(e*e); S=2*eta0*dawsn(e); print("kap=0: V/V0=%.10f, int check innov %.2e"%(1-np.trapezoid(S*S*w,e)/np.trapezoid(w,e),0))
if __name__=="__main__": main()
