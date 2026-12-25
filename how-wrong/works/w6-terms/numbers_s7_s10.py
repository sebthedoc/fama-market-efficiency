"""Numbers of sections 7 to 10. Parts: day, two, cap, entry (none: all). Floating point."""
import sys,numpy as np
from scipy.optimize import brentq
from scipy.special import hyp1f1 as M,logsumexp
from scipy.integrate import quad,solve_ivp
P=sys.argv[1:] or ['day','two','cap','entry']
R=lambda V:np.sqrt(1-V)*np.arctanh(np.sqrt(1-V))
if 'day' in P:
    print('One fact, sigma_z=H=S_0=1. Capacity, pay, end error share, typical end error if the fact is worth 30 per cent')
    hb=lambda p:-p*np.log(p)-(1-p)*np.log(1-p)
    z=np.linspace(-8,8,1601);w=np.exp(-z*z/2);lw=np.log(w/w.sum());g=np.array([-1.,1]);lm=np.log([.5,.5])
    for T in (.5,1,3,10,100):
        lam=np.sqrt(1+1/(4*T*T))-1/(2*T);S=lam/T;pay=lam-np.log(1+T*lam)/(2*T)
        K=T*np.outer(g,z);b=np.zeros(len(z))
        for _ in range(20000):
            a=logsumexp(K-b+lw,axis=1);nb=logsumexp(K-a[:,None]+lm[:,None],axis=0);d=abs(nb-b).max();b=nb
            if d<1e-12:break
        W=np.exp(K-a[:,None]-b+lm[:,None]+lw);q=W.sum(0);m=(W*g[:,None]).sum(0)/q;rev=(W*np.outer(g,z)).sum();I=(W*(K-a[:,None]-b)).sum()
        S2=1-(q*m*m).sum();u=np.linspace(1e-7,1-1e-9,400001);bd=(np.sqrt(1-u)-(np.log(2)-hb((1+np.sqrt(1-u))/2))/T).max()
        print('T=%-4g normal: pay %.4f end %.4f typical %.1f | two values: pay %.4f end %.4f typical %.1f | bound, two values %.4f'%(T,pay,S,30*S**.5,rev-I/T,S2,30*S2**.5,bd))
if 'two' in P:
    print('Two values, a=sigma_z=1: the edge. omega V c(V) leak, over the larger bound')
    def gam(w):
        f=lambda G:2*G*(G-w)*M(1-w*G,1.5,-(G-w)**2)-M(-w*G,.5,-(G-w)**2)
        G=np.linspace(max(w,0)+1e-6,max(w,0)+1.2,2401);F=[f(x) for x in G]
        for i in range(2400):
            if F[i]*F[i+1]<0:
                r=brentq(f,G[i],G[i+1],xtol=1e-14)
                if min(M(-w*r,.5,-t*t) for t in np.linspace(0,r-w,200))>0:return r
    def edge(w):
        G=gam(w);n=G-w;u=lambda v:M(-w*G,.5,-v*v);y=lambda v:2*G*v*M(1-w*G,1.5,-v*v)/u(v);d=lambda v:u(v)**2*np.exp(v*v)
        q=lambda f:quad(f,0,n,epsabs=1e-11,limit=400)[0];Z=q(d);V=1-q(lambda v:y(v)**2*d(v))/Z
        return V,G-w*(1-V),q(lambda v:min(y(v),1-1e-15)*np.arctanh(min(y(v),1-1e-15))*d(v))/Z
    for w in (-2,-1,-.5,0,.5,1,3,8):
        V,c,L=edge(w);print('%5.1f %.4f %.4f %.3f %.2f'%(w,V,c,L,L/max(R(V),c*c/2/V)))
    w=brentq(lambda w:edge(w)[0]-.4,-.5,0.);print('largest pay at V=.4: %.4f leak %.4f'%edge(w)[1:])
    from two_value_region import at
    print('V=.4: pay, least leak, two bounds, sum, capacity needed')
    for m in (.462,.7,.8,.85,.9,.915):
        r=at(.4,m)[2];print('%.3f %.4f  %.4f %.4f %.4f  %.4f'%(r[1],r[2],R(.4),r[1]**2/.8,R(.4)+r[1]**2/.8,r[2]/r[1]),flush=True)
    print('T_0 at V=.4: %.4f'%np.sqrt(2*R(.4)/.4))
if 'cap' in P:
    def expl(C,s):
        e=lambda y:np.exp(-y*y/(1-y*y)/C**2);l=lambda y:2*e(y)/(C*(1-y*y))**2;q=lambda f:quad(f,0,s,epsabs=1e-12,limit=300)[0]
        A=e(s)/s if s<1-1e-9 else 0.;n=q(l)+A;return 1-(q(lambda y:y*y*l(y))+A*s*s)/n,q(lambda y:e(y)/(1-y*y))/n
    print('Cap, least error one asset, many (V and dollars for a value 90 or 110); leak at V=.4 and .6, one asset, many')
    for C in (1.,2.,3.,5.):
        V1=expl(C,1-1e-9)[0];Vn=brentq(lambda V:R(V)-C*C/2,1e-14,1-1e-9);o='%g  %.4f %.2g  $%.1f $%.2g '%(C,V1,Vn,10*V1**.5,10*Vn**.5)
        for V in (.4,.6):o+=' | '+('%.4f'%expl(C,brentq(lambda s:expl(C,s)[0]-V,np.sqrt(1-V)*.999,1-1e-7))[1] if V>V1 else 'none')+' '+('%.4f'%R(V) if V>Vn else 'none')
        print(o)
if 'entry' in P:
    sys.path.insert(0,'existence');from env import solve,Vhat
    C=brentq(lambda c:Vhat(c)-.5,.5,4);e=1e-4;d=(Vhat(C+e)-Vhat(C-e))/2/e;f=np.array([.1,.3,1,3,10,100])
    print('Entry, one switch per two units of time (q=1/2), k=1/4: total capacity %.4f, slope term %.4f'%(C,C*-d))
    print('first-order error N=10,30,100: ',['%.4f'%(.5-C*d/N) for N in (10,30,100)],' share of the rent earned by an entrant of size S/total',list(zip(f,['%.3f'%(x[1]*4) for x in solve(C,f*C,1201)])))
