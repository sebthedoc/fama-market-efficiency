"""Simulated lives, log utility. Start at phi0,a0; phi=phi0 e^-t (t in 1/nu); wealth moves with gains, losses, bill.
Median time until e is half its start, and until e < v/5; wealth at the end; and the same after wealth is cut by half at the start.
argv: chi/nu"""
import sys,numpy as np
from pde import march
from scipy.interpolate import RegularGridInterpolator as RI
dl=float(sys.argv[1]);lo=max(np.sqrt(2*dl)*1.0001,.02);LP=np.linspace(np.log(lo),np.log(3.),140)
o=march(dl,np.exp(LP),n=161);a=o[float(np.exp(LP[0]))][0] if float(np.exp(LP[0])) in o else next(iter(o.values()))[0]
P=sorted(k for k in o if k!='break');LP=np.log(P);ya=np.log(a)
g=lambda j:RI((LP,ya),np.array([o[p][j] for p in P]),bounds_error=False,fill_value=None)
fF,fS,fm=g(1),g(2),g(4);rng=np.random.default_rng(1);h=.004;M=4000
def F(phi,y): return np.where(phi>P[0],fF(np.column_stack([np.full(len(y),np.log(max(phi,P[0]))),y])),phi if dl else phi/(1+np.exp(y)))
def life(p0,a0,cut=1.):
    y=np.full(M,np.log(a0*cut));e0=F(p0,np.full(1,np.log(a0)))[0];t=0;half=np.full(M,np.nan);small=half.copy();up=np.zeros(M);es=F(p0,y)[0]
    while t<12 and (np.isnan(half).any() or np.isnan(small).any()):
        phi=p0*np.exp(-t);Fx=F(phi,y);half[np.isnan(half)&(Fx<es/2)]=t;small[np.isnan(small)&(Fx<.2)]=t;up=np.maximum(up,Fx/es)
        X=np.column_stack([np.full(M,np.log(max(phi,P[0]))),y]);S=fS(X);m=fm(X)*(phi>P[0] or dl==0);u=np.maximum(phi-Fx,0)/np.exp(y)
        ex=u*S;T=np.maximum(u,np.sqrt(2*dl)/S)
        y=y+(u*S*S*T-dl*m-.5*ex**2)*h-ex*np.sqrt(h)*rng.normal(size=M);t+=h
    return es/p0,np.nanmedian(half),np.nanmedian(small),np.median(np.exp(y))/(a0*cut),(up>1.1).mean()
print('chi/nu',dl,' columns: e/f at start, median time to half, median time to e<0.2v, median wealth end/start, share of paths where gap first grew >10%')
for p0 in (1.,2.5):
    for a0 in (.03,.1,.3,1,3,10,30): print(' phi0',p0,'a0',a0,np.round(life(p0,a0),3),' after wealth cut by half',np.round(life(p0,a0,.5),3)[:3],flush=True)
