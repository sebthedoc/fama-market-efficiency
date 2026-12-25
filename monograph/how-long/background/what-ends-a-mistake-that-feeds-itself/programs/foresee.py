"""Returns when correctors foresee everything (small, no fear of risk, ample money, bill h a year).
Equilibrium: e(t) = min over s>=t of [ max(0,F-V)(s) + h (s-t) ], with F, V driven by e itself. Solved for the whole path by iteration.
Reports the largest violation (residual), and the course. Time H years, step dt."""
import math,sys
a1,w,p,k,m=.8,.14,.05,.9,3.;n0=1+k/w;E=(1-1/m)/n0
def solve(a2,hh,H=240,dt=.04,push=1.01,it=700,damp=.08,start=None):
    N=int(H/dt);h=hh*E;D=(1-p)/a1+p/a2;b=n0*m/D
    q1,q2,qv=(math.exp(-r*dt) for r in(a1,a2,w));c1,c2,cv=(1-p)*(1-q1)/a1,p*(1-q2)/a2,k*(1-qv)/w
    def drive(e):
        F,G,V=push*(1-1/m)*(1-p)/a1/D,push*(1-1/m)*p/a2/D,k/w*E;g=[]
        for i in range(N):
            g.append(F+G-V); x=g[-1] if e is None else e[i]; x=x if x>0 else 0.
            S=F+G; r=b*(1-S)*x if S<1 else 0.
            F=F*q1+r*c1;G=G*q2+r*c2;V=V*qv+x*cv
        return g
    g=drive(None);free=[max(0,x)/E for x in g];e=[max(0,x) for x in g] if start is None else [start*E]*N;best=9;keep=None
    for j in range(it):
        g=drive(e);t=[0.]*N;c=max(0,g[-1]);t[-1]=c
        for i in range(N-2,-1,-1):
            c=min(max(0.,g[i]),c+h*dt);t[i]=c
        M=int(.75*N);res=max(abs(x-y) for x,y in zip(t[:M],e[:M]))/E
        if res<best:best=res;keep=(e[:],g[:])
        if res<3e-3:break
        e=[x+damp*(y-x) for x,y in zip(e,t)]
    return best,j,free,[x/E for x in keep[0]],[x/E for x in keep[1]],dt
if __name__=="__main__":
    a2,hh,push=map(float,sys.argv[1:4]);st=float(sys.argv[4]) if len(sys.argv)>4 else None
    r,j,free,e,g,dt=solve(a2,hh,push=push,start=st);M=int(180/dt)
    f=lambda z:"top %.2f mean %.2f share of time above .1: %.0f%%"%(max(z[:M]),sum(z[:M])/M,100*sum(x>.1 for x in z[:M])/M)
    print("a2 %.2f bill %.2f push %.2f start %s | residual %.4f after %d | alone: %s | foreseeing: %s | every 10 years:"%(a2,hh,push,st,r,j,f(free),f(e))," ".join("%.2f"%e[int(t/dt)] for t in range(0,181,10)),flush=True)
