from gap import *
s=solve(.5,.5,1e9); q=s['z']*s['v']-s['E']; i=np.argmax(q[:-60]); print('ample',s['z'][i],q[i])
for a in(.01,.1,1,3,10): 
  s=solve(.5,.5,a); q=s['z']*s['v']-s['E']; i=np.argmax(q[:-60]); print(a,s['z'][i],q[i],s['E'][i])
for h in(.01,.005):
  for A in((.1,.3),(.3,1),(1,3),(3,10)):
    S=[solve(.5,2,a,h=h) for a in A]; d=S[1]['E']-S[0]['E']; i=np.argmax(d); print(h,A,'rise of E',d[i],'at',S[0]['z'][i],'edges',[edge(s) for s in S],'half at 1.5',[round(half(s,1.5),4) for s in S])
    T_=[solve(.5,2,a,h=h,hedge=False) for a in A]; print('   without hedging: rise',np.max(T_[1]['E']-T_[0]['E']))
