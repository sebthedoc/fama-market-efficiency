"""Scores from best_score.py's linear programme, verified by interval arithmetic. phi=psi' with psi'' piecewise linear on a grid of step 0.05 up to 6, psi''=1 beyond.
Verified: 0<psi'', 0<=x-phi<=1 for x>=0, and the certificate psi''(x)+rho phi(x)<=A+B(x-m)^2 for every m in [0,1] (some rho) and all x."""
import numpy as np, re, best_score as b
from flat_certify import J,up,dn
from multiprocessing import Pool
from scipy.optimize import linprog
from mpmath import iv
def polish(V):                                    # LP result, then pushed inside the constraints and rounded
    _,v,B,g=b.solve(V,1.8); g=np.maximum(g,.002); g[-1]=1.
    y=np.linspace(0,6,120*30+1); gy=np.interp(y,b.x,g); c=np.max(abs(np.r_[0,np.cumsum((1-(gy[1:]+gy[:-1])/2)*np.diff(y))])); sl=max(abs(np.diff(g)))/.05; g=1-(1-g)*min(1,(1-2e-5-(.05/6)**2/8*sl)/c); return np.round(g,6),float('%.5g'%B)
def certify(V,M=1500,K=6):
    g,B=polish(V); n=b.n; d=J(.05); d=J(dn(.05),up(.05)); ph=[J(0.)]
    for i in range(n-1): ph.append(ph[-1]+d*J(.5)*(J(g[i])+J(g[i+1])))
    sl=max(abs(np.diff(g)))/.05*(1+1e-9); w=.05/K*(1+1e-9); P=[];G=[];F=[]
    for i in range(n-1):
        for r in range(K+(i==n-2)):
            t=J(r/K)*1.; s=d*t; gi=J(g[i])+t*(J(g[i+1])-J(g[i])); P.append(d*J(float(i))+s);G.append(gi);F.append(ph[i]+s*J(.5)*(J(g[i])+gi))
    st=lambda Z:J(np.array([float(z.lo) for z in Z]),np.array([float(z.hi) for z in Z])); P,G,F=st(P),st(G),st(F)
    gap=(P-F).abs(); i1=int(np.argmax(g>1)) if (g>1).any() else n-1; assert i1>0 and (P-F).lo[K*i1:].min()>.01  # x-phi increases while psi''<=1, then stays above 0.01
    assert g.min()>0 and gap.hi.max()+w*w/8*sl<=1, (g.min(),gap.hi.max())
    e=np.linspace(0,1,M+1); mid=(e[1:]+e[:-1])/2; keep=b.ms; b.ms=mid; _,rho=b.ev(g,B,V); b.ms=keep; m=J(e[:-1,None],e[1:,None]); r=J(rho[:,None]); top=np.full(M,-np.inf); c=J(float((P-F).lo[-1]),float((P-F).hi[-1])); U=J(float(P.lo[-1]),float(P.hi[-1]))
    for s in (1.,-1.):
        f=G+(s*r)*F-J(B)*(s*P-m).sq(); top=np.maximum(top,up(f.hi.max(1)+w*w/8*(2*B+abs(rho)*sl)*(1+1e-9)))
        vert=J(1.)+r*(m-s*c)+r.sq()*(4*J(B)).inv(); X=m+r*(2*J(B)).inv(); end=J(1.)+(s*r)*(U-c)-J(B)*(s*U-m).sq()
        ins=(X.hi<U.lo) if s==1 else (X.lo>-U.lo); top=np.maximum(top,np.where(ins,end.hi,vert.hi)[:,0])
    return V,float(up(top.max())),B
if __name__=="__main__":
    Vs=[.1,.14,.2,.27,.35,.42,.5,.58,.68,.78,.86,.95,1.08,1.25,1.45,1.65,1.85,2.1,2.4,2.8,3.3,4.]
    with Pool(8) as p: C=p.map(certify,Vs,chunksize=1)
    for V,A,B in C: print("V=%.4g A=%.7f B=%.5g  N(V)<=%.5f"%(V,A,B,A+B*V))
    old=[tuple(map(float,re.search(r'A=(\S+) B=(\S+)',x).groups())) for x in open('flat_certify.out') if x.startswith('V=')]
    Li=[(1.,0.)]+[(A+1e-7,B*1.001) for A,B in old]+[(A,B) for _,A,B in C]      # printed values of the old pairs, rounded outwards
    V1=.005; pts=sorted({V1,60.}|{(a2-a1)/(b1-b2) for i,(a1,b1) in enumerate(Li) for a2,b2 in Li[:i] if b1!=b2 and V1<(a2-a1)/(b1-b2)<60})
    val=lambda v:min(((iv.mpf(A)+iv.mpf(B)*iv.mpf(v)) for A,B in Li),key=lambda z:float(z.b))
    for name,cst in (("general",iv.mpf(.5)),("centred",iv.mpf(2))): print(name,"sup for V/h^2>=.005: %.5f at %.4f"%max((float((val(v)/(cst*iv.mpf(v)*iv.log(iv.exp(1)+1/(cst*iv.mpf(v))))).b),v) for v in pts))
    for sh in (.4,.5,.55,.6,.65,.7):
        V=np.floor((max((sh-A)/B for A,B in Li if sh>A)-1e-6)*1e4)/1e4; assert val(V).b<sh; t=1-sh; print("share %.2f: V/h^2>=%.4f, frontier %.4f, centred %.4f; cube root %.4f, %.4f; approximate %.4f, %.4f"%(sh,V,t*t*V/2,2*t*t*V,*(np.array([.5,2])*t*t*V*(np.pi/4)**(2/3)*4/9),*(np.array([.5,2])*t*t*V*(np.pi/4)**(2/3)/1.625**2)))
    print("hidden order s, surplus, bound:",[(s,round(1-1/s,4),round(float(val(s*s/3).b),4)) for s in (1.2,1.57,2,2.5,3)])
    print("w, N(w):",[(w,np.ceil(1000*float(val(w).b))/1000) for w in (.01,.05,.1,.3,.5,1,2,4)])
