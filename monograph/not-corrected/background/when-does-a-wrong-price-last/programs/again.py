import sys; sys.path.insert(0,'.')
import numpy as np
from market import *
def go(name,T,dt,**p):
    s=60; rng=np.random.default_rng(2); q={k:np.full(s,float(x)) for k,x in p.items()}
    B=rng.uniform(.02,1,s);w=10**rng.uniform(-3,1,s);h=rng.uniform(0,1,s)*(p['rho']>0)*.5
    S,D,lo,hi=run([B,h,u0(B,h,w,q)],q,T,dt); a=S[0]>1e-3
    print(name,"lasting",a.sum(),"of",s,"e range",(round(lo[a].min(),4),round(hi[a].max(),4)) if a.any() else None)
base=dict(b0=.5,beta=4,mu=1,rho=0,L=.9)
# e1=.1798,e2=.6952; e2<e_c : e0=.3,e_c=.8, and gap case e0=.17
go("gap k/y<e1<e2<e_c (e0=.17,e_c=.8,y=.3)",400,.05,**base,e0=.17,y=.3,om=.9*.3*.63)
# order: units answer, e1<k/y, level not steady
print("e1,e2 with rho=1.5,beta=8:",roots(.5,8,2.5))
go("units rho=1.5 mu=.1, k/y=.2>e1, e_c=.22",700,.05,b0=.5,beta=8,mu=.1,rho=1.5,L=.3,e0=.2,y=.3,om=.3*.3*.02)
go("units rho=1.5 mu=.1, k/y=.5>e2, idle",700,.05,b0=.5,beta=8,mu=.1,rho=1.5,L=.3,e0=.5,y=.3,om=.3*.3*.02)
# theorem C slow money, vary e_c around the fold
L=.9; b0,beta,e0=.5,4,.17
for ec in (.3,.36,.4,.42,.44,.46,.5):
    b=b0+beta*ec;x=1-1/b-ec;R=beta*(b-1)/b**2
    for y in (.02,): 
        print("ec",ec,"R %.3f (1-l)D %.3f"%(R,(1-L*x)*(b-1)),end=" "); go("slow y=%g"%y,2500,.1,b0=b0,beta=beta,mu=1,rho=0,L=L,e0=e0,y=y,om=L*y*(ec-e0))
