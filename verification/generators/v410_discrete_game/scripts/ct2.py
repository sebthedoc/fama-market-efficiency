"""Continuous-time two-state game, sigma_z=1, value +-m, m=sqrt2, switching a/2 each way, a=1/4, rent kap.
(i) value G0 of the frictionless (centred) problem; (ii) free-boundary problem of a Markov equilibrium.
Integration in r=sqrt(1-p), in which g/r is smooth up to the belief boundary."""
import numpy as np, sys, time
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, fsolve
a=.25; m=2**.5; R=.5**.5
kw=dict(rtol=1e-9,atol=1e-11,method='RK45')
def frictionless(G,dense=False):
    # by symmetry work near p=1: K odd, D=W+-W-, dD/dp=-2m/g, g=(G-(1-2p)aD/2)/m
    c=np.sqrt(2*a); D0=-2*G/a
    r0=1e-4
    # state D-D0 and gh=g/r;  g m = G+(1-2u)aD/2, D=D0+2*2m... 
    def rhs(r,Y):
        gh=Y[0]; D=Y[1]; u=r*r; g=gh*r
        Du=2*m/g; gu=(-a*D+(1-2*u)*a/2*Du)/m
        return [(2*r*gu-gh)/r,2*r*Du]
    c1=(-a*D0)/m*(2/3)*0
    s=solve_ivp(rhs,(r0,R),[c,D0+4*m*r0/c],dense_output=dense,**kw); return s if dense else s.y[1,-1]
def region2(G,D0,kap,rend,dense=False):
    c=np.sqrt(2*a); E0=2*m-kap; c1=(G-a*D0/2)/(E0*(.5+a/(2*c*c))); r0=1e-3
    def rhs(r,Y):
        gh,D,w=Y; g=gh*r; u=r*r; p=1-u; Em=2*m*p-kap
        gp=2*((m*g+(a/2)*D-G)/Em+(a/2)*(1-2*p)/g+g/p)
        wu=2*(G+(a/2)*D+((a/2)*(1-2*p)+g*g/p)*w)/(g*g)
        return [(-2*r*gp-gh)/r,2*r*(w+Em/g),2*r*wu]
    # w regular at u=0: w=w0+w1 r+..., from HJB+: w0=(2G+aD0)/a, r^1 order fixes w1
    w0=(2*G+a*D0)/a; w1=0.
    # ½c²r²·W_uu, W_uu=w1/(2r): c² w1/4 - (−a/2)w1·... => (c²/4+a/2) w1 = (a/2) D1, D1=2E0/c
    w1=(a/2)*(2*E0/c)/(c*c/4+a/2)
    return solve_ivp(rhs,(r0,rend),[c+c1*r0,D0+2*E0*r0/c,w0+w1*r0],dense_output=dense,**kw)
def resid(X,kap,full=False):
    G,D0,rs=X
    if not(.02<rs<R): return [1e3]*3
    s=region2(G,D0,kap,rs,full); gh,D,w=s.y[:,-1]; g=gh*rs; ps=1-rs**2
    if s.t[-1]<rs*.999999: return [1e3]*3
    foc=2*m*(1-ps)-kap-g*w; Y=a*D/(2*(m-kap)); rel=g*m-(G-m*(1-2*ps)*Y)
    t=solve_ivp(lambda p,D:-2*(m-kap)*m/(G-m*(1-2*p)*a*D/(2*(m-kap))),(ps,.5),[D],dense_output=full,**kw)
    return ([foc,rel,t.y[0,-1]],s,t) if full else [foc,rel,t.y[0,-1]]
if __name__=="__main__":
    t0=time.time()
    gs=np.linspace(.2,1.2,11); fs=[frictionless(G) for G in gs]; print("shoot",list(zip(gs.round(2),np.round(fs,4))),flush=True)
    G0=None
    for i in range(10):
        if fs[i]*fs[i+1]<0: G0=brentq(frictionless,gs[i],gs[i+1],xtol=1e-12); print("frictionless G0=%.8f"%G0,flush=True)
    for kap in [float(x) for x in sys.argv[1:]] or [.2**.5]:
        th=1-kap/m; print("kappa=%.6f centred supremum theta*G0=%.6f"%(kap,th*G0),flush=True); seen=[]
        for G in np.linspace(.8*th*G0,1.4*th*G0,7):
            for D0 in np.linspace(-6,-1,6):
                for rs in (.35,.45,.55,.65):
                    if time.time()-t0>85: break
                    try: X,inf,ier,_=fsolve(resid,[G,D0,rs],args=(kap,),full_output=True,xtol=1e-10)
                    except Exception: continue
                    if ier==1 and max(abs(inf['fvec']))<1e-7 and not any(np.allclose(X,q,atol=1e-5) for q in seen):
                        seen.append(X); print("root Gamma=%.7f Delta(1)=%.7f p*=%.7f"%(X[0],X[1],1-X[2]**2),"res %.1e"%max(abs(inf['fvec'])),flush=True); np.save("out/ct2_root_%.4f.npy"%kap,X)
