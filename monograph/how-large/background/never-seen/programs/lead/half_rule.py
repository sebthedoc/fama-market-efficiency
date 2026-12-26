"""Lead: the rule lam = 2a + R (theta = 1/2). Seed 20261227.
1 safety for every V<2k<V_0 while half the capacity stays outside; 2 hidden accounts (S1); 3 other equilibria; 4 omega table."""
import numpy as np
rng=np.random.default_rng(20261227)
def pr(V,V0,k2,a=.5,th=.5):
    x=V0/V-1; R=a*x; eta=np.sqrt(k2/V)-1; lam=2*a+2*R*th; rho=eta*(lam+2*R)/(2*R); return R,eta,lam,rho
# 1 worst ratio rho*lam*max(Do/m,1)/((1+rho)Do), Do = a+2R theta', theta' >= 1/2; m=a+R
n=2_000_000; V0=1.; k2=rng.uniform(0,1,n)**rng.integers(1,6,n); V=k2*rng.uniform(0,1,n)**rng.integers(1,6,n)
ok=(V>1e-12)&(k2>V); V=V[ok];k2=k2[ok]; a=.5
R,eta,lam,rho=pr(V,V0,k2); worst=0
for tp in(.5,.6,.8,1.,3.):
    Do=a+2*R*tp; worst=max(worst,(rho*lam*np.maximum(Do/(lam-a),1)/((1+rho)*Do)).max())
print("1 cases",V.size,"largest ratio (safe if <=1)",worst)
print("2-3 example k=.1: V lam rho | inside share withstood | hidden threshold in T | other roots V'")
w=np.concatenate([[0],np.logspace(-3,4,3000)]); al=np.linspace(.002,.998,250)
for V in(.18,.15,.1,.05,.02,.01,.005,.002,.0005):
    R,eta,lam,rho=pr(V,1.,.2); m=lam-a; D=a+2*R; c=np.sqrt(1-2*a*V); g=c; T=c/np.sqrt(.2*V)
    H=g/(D+1j*w); B=rho*(lam/(m-1j*w)-1)*H
    A=al[:,None]; aa=A*(B-H).real; dd=(1-A)*(-H.real); od2=A*(1-A)*np.abs(-H.real+B/2)**2
    ev=(aa+dd)/2+np.sqrt((aa-dd)**2/4+od2); thr=1/(2*ev.max())/T
    # least outside share: rho lam max(Do/m,1) <= (1+rho) Do
    tp=np.linspace(0,1,200001); Do=a+2*R*tp; s=rho*lam*np.maximum(Do/m,1)<=(1+rho)*Do*(1+1e-12)
    Vs=np.exp(np.linspace(np.log(1e-7),np.log(1-1e-9),2000001)); RR=a*(1/Vs-1); f=Vs*(1+rho*2*RR/(lam+2*RR))**2-.2
    i=np.where(np.sign(f[1:])!=np.sign(f[:-1]))[0]
    print("%.4f %.3f %.3f | %.1f%% | %.1f | %s"%(V,lam,rho,100*(1-tp[s][0]),thr,[round(float(Vs[j]),4) for j in i if abs(Vs[j]/V-1)>1e-3]))
print("4 omega and floor/2k at d=.04")
for t in(5,10,20,40): o=1-np.exp(-.04*t); print(t,round(o,3),round(1/o**2,2))
