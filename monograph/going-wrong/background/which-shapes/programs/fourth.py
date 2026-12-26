import sys,time,numpy as np
from engine import *
t=time.time(); N=2000; q=draw(N)
def line(k,q,ad):
    E_,h,b=run(q,ad); R,F,H,X=judge(E_,h); a=R&F&H; T10=X[:,4]<=10
    print('%-52s R %4d F %4d B %4d all %4d (back within 10 years %4d) median years back %5.1f [%.0fs]'%(k,R.sum(),F.sum(),H.sum(),a.sum(),(a&T10).sum(),np.median(X[a,4]) if a.any() else 0,time.time()-t),flush=True)
L=[('nothing',{}),('90 % of believers leave at once after 5 %',dict(flee=.05,who=.9)),('all leave (99 %)',dict(flee=.05,who=.99)),('half leave',dict(flee=.05,who=.5)),('90 %, after a fall of 15 %',dict(flee=.15,who=.9)),('90 %, over a month',dict(flee=.05,who=.9,over=1/12)),('90 %, over half a year',dict(flee=.05,who=.9,over=.5)),('90 % + units last 10 times',dict(flee=.05,who=.9,wear=.1)),('99 % + units last 10 times',dict(flee=.05,who=.99,wear=.1)),('call 98 % + units last',dict(halt=.05,cut=.02,wear=.1)),('call 98 % alone',dict(halt=.05,cut=.02))]
for k,ad in L: line(k,q,ad)
n={**q,'l':q['l']*0+1e-6,'C':q['C']*0+1e-6}
for k,ad in (L[0],L[2],L[8]): line('no loans: '+k,n,ad)
