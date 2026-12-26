import sys,time,numpy as np
from engine import *
t=time.time(); N=2000; part=sys.argv[1]
def line(k,q,ad,**kw):
    E_,h,b=run(q,ad,**kw); R,F,H,X=judge(E_,h)
    big=np.nan_to_num(X[:,2]*(X[:,0]-X[:,3]))>=.1            # other mark for sudden: a tenth of the value lost in a month
    R2=X[:,1]>=2; H2=(X[:,3]<=-.05)&(X[:,4]>=2)               # milder marks for rise and hole
    print('%-46s R %4d F %4d B %4d RF %3d RB %3d all %3d | sudden = .1 in a month: all %3d; milder R,B: %3d | of %d [%.0fs]'%(k,R.sum(),F.sum(),H.sum(),(R&F).sum(),(R&H).sum(),(R&F&H).sum(),(R&big&H).sum(),(R2&F&H2).sum(),len(R),time.time()-t),flush=True)
if part=='a':
    q=draw(N)
    for w in (1.,.1):
        for hl in (.05,.15):
            for c in (.5,.25,.02): line('wear %.1f, after fall of %.2f total cut to %.2f'%(w,hl,c),q,dict(wear=w,halt=hl,cut=c))
if part=='b':
    base=dict(); wear=dict(wear=.1); cut=dict(halt=.1,cut=.02); both={**wear,**cut}
    for nm,q in (('other draw',draw(N,seed=11)),('building weaker (kap 0 to 1.5)',{**(z:=draw(N,seed=12)),'kap':z['kap']*.375}),('lower loans (l .3 to .5)',{**(z:=draw(N,seed=13)),'l':.3+(z['l']-.3)/3}),('faster crowds (talk 1 to 3)',{**(z:=draw(N,seed=14)),'gam':1+(z['gam']-.3)/.6})):
        print(nm)
        for k,ad in (('  nothing',base),('  units last',wear),('  lenders call',cut),('  both',both)): line(k,q,ad)
if part=='c':
    q=draw(1000); line('both, step .004',q,dict(wear=.1,halt=.1,cut=.02)); line('both, step .001, lenders .02',q,dict(wear=.1,halt=.1,cut=.02),dt=.001,keep=20)
    line('nothing, step .001, lenders .02',q,{},dt=.001,keep=20)
