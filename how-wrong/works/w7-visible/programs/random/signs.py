"""Signs over a grid of cases: E/f falling, E falling in capital, regression rate and time to half rising in capital."""
import sys
from gap import *
sw=float(sys.argv[1]); A=(.01,.03,.1,.3,1,3,10,1e9)
for k in(.2,.5,1,1.5,2):
  S=[solve(1/sw,k,a,h=.01) for a in A]; b=[beta(s) for s in S]
  star=max(np.max((s['z']*s['v']-s['E'])[:-60]) for s in S); fall=max(np.max(t['E']-s['E']) for s,t in zip(S,S[1:]))
  H=np.array([[half(s,z) for z in(.5,1,1.5,2,3,4)] for s in S])
  R=np.array([[rate(s,z) for z in(.5,1,1.5,2,3,4)] for s in S])
  print('s/w',sw,'k',k,'max(zE\'-E) %.1e'%star,'max rise of E with a %.1e'%fall,'smallest step of beta %.1e'%np.diff(b).min(),'beta max %.3f'%max(b),'smallest step of time to half by size',np.diff(H,axis=0).min(0).round(4),'momentary rate, ample minus a=.01',(R[-1]-R[0]).round(2))
