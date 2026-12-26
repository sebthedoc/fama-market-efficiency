import sys,time,numpy as np
from engine import *
t=time.time(); N=2000; q=draw(N); M={k:np.array([x]) for k,x in dict(l=.8,gam=.8,a=.1,v=.8,C=.98*.64*.2/.36,mu=.1,kap=2.).items()}
A={'nothing added':{},'units last 10 times longer than built':dict(wear=.1),'units last 4 times longer':dict(wear=.25),'units take 3 years to build':dict(delay=3.),
'owners at a loss give up 5 times slower':dict(hold=.2),'lenders lend nothing new after a fall of 5 %':dict(halt=.05),'lenders cut the total to half after a fall of 5 %':dict(halt=.05,cut=.5),
'no newcomers after a fall of 5 %':dict(fewer=.05),'half the newcomers after a fall of 5 %':dict(fewer=.05,left=.5),'long lasting + 3 years to build':dict(wear=.1,delay=3.),'long lasting + lenders cut to half':dict(wear=.1,halt=.05,cut=.5),'long lasting + no newcomers':dict(wear=.1,fewer=.05)}
E_,h,b=run(M,dt=.001,tau=.005,keep=5); print('market M again: top, years up, month share, low, years back',judge(E_,h)[3].round(3),flush=True)
for k in list(A)[int(sys.argv[1])::int(sys.argv[2])]:
    E_,h,b=run(q,A[k]); R,F,H,X=judge(E_,h)
    print('%-52s R %4d F %4d B %4d RF %3d RB %3d FB %3d all %3d of %d  [%.0fs]'%(k,R.sum(),F.sum(),H.sum(),(R&F).sum(),(R&H).sum(),(F&H).sum(),(R&F&H).sum(),N,time.time()-t),flush=True)
