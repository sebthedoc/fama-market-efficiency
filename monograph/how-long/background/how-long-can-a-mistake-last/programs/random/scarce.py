from gap import *
A=(0.01,.1,.3,1,3,10,1e9)
for sw,k in((.5,.5),(1,.5),(1,1),(2,1),(1,.2)):
  print('\ns/w',sw,'k',k,'| a, edge, border z, beta, size rms, rate z=.5,1,2,3,4 | median-type: exp time to half from z=1,2,3,4 | time to half of expected gap z=1,2,3 | time from z=3 to size .3,.1')
  for a in A:
    s=solve(1/sw,k,a); r=lambda x:round(float(x),3)
    tt=[r(T(3,inv(s,c))) if inv(s,c)<3 else 0 for c in(.3,.1)]
    print('%g'%a,r(edge(s)),r(border(s)),'%.4f'%beta(s),r(np.sqrt(mean(s['z'],s['E']**2))),'|',[r(rate(s,z)) for z in(.5,1,2,3,4)],'|',[r(half(s,z)) for z in(1,2,3,4)],'|',[r(meanhalf(s,z)) for z in(1,2,3)],'|',tt)
