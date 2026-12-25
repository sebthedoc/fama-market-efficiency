# Every number in crystal.tex that is our own arithmetic. Inputs are published or named as assumptions.
from math import sqrt,erf,exp,pi
phi=lambda x:exp(-x*x/2)/sqrt(2*pi); Phi=lambda x:(1+erf(x/sqrt(2)))/2
psi=lambda k:phi(k)-k*(1-Phi(k))
print("1 stub: 3Com 81.81 - 1.525*Palm 95.06 =",round(81.81-1.525*95.06,1))
for r in (.0001,.001,.01,.1): print("2 rho",r,"floor share of one person's error",round(sqrt(r),4),"worth at most",round(1/r))
for q in (.25,.35,.41,.413): print("3 Palm fee",q,"for 9 months, dollars",round(q*.75*1.525*95.06,1),"share of 63.16 (to zero):",round(q*.75*1.525*95.06/63.16,2),"share of 73.16 (to the cash of 10):",round(q*.75*1.525*95.06/73.16,2))
k2=.02; V1=k2**(1/3); print("4 worth curve, V0=1, 2k=.02: V1",round(V1,3),"peak",round((1-V1)**1.5,3),"no-rent worth there",round(sqrt(1-V1),3))
C=3/2**(4/3)
print("5 divided knowledge: C*",round(C,3))
for m in (2,10):
  V0=.3**2; tk=.01**2; V=C*((m-1)*tk)**(2/3)*V0**(1/3)
  print("   m",m,"edge of each trader 1%%, error of the price %.1f%%"%(100*sqrt(V)),"condition 2k<V0/m",tk<V0/m,"all-rules floor %.1f%%"%(100*sqrt(m*tk)))
print("6 shared demand s against capital K; gap relative to gap without correctors")
for k in (0,.5,1,2): print("   K/s",k,round(psi(k)/psi(0),4))
print("   from K/s=2: capital halved x%.1f; demand doubled x%.1f; both x%.1f"%(psi(1)/psi(2),2*psi(1)/psi(2),2*psi(.5)/psi(2)))
a,s=.086,.307
print("7 twins: ratio",round(a/s,2),"years for an expected t of 2:",round((2/(a/s))**2),"; with a wrong belief of the ratio .4:",round((2/.4)**2))
print("8 Royal Dutch: days invested",15*126,"years",round(15*126/260,1),"sample years",round(22.2,1))
print("9 gain limit at even odds",round(phi(0),3))
print("10 pull of closed-end funds: half of the distance gone in months",round(__import__('math').log(.5)/__import__('math').log(1-.084),1))
print("11 shares: .5**5 =",.5**5,"= 1 /",2**5)
print("12 resale: hold to the end, both groups",.5*90+.5*10,.5*60+.5*40,"; with resale",.5*90+.5*40)
from math import log
def inv(p):
    lo,hi=-9,9
    for _ in range(80):
        m=(lo+hi)/2; lo,hi=(m,hi) if Phi(m)<p else (lo,m)
    return lo
print("13 few shares: price above the middle, in units of the spread, and with a spread of 30%")
for q in (.5,.2,.05,.005): print("   shares for one in",round(1/q),":",round(inv(1-q),2),round(30*inv(1-q)),"%")
print("14 followers: first push multiplied by",[(b,round(1/(1-b),1)) for b in (.5,.8,.9)])
d=log(2)/3; r=d*.3/.2; print("15 proof of a 30 per cent gap with half-life 3y and swing 20 per cent: yearly gain %.1f per cent, ratio %.2f, years %.0f"%(30*d,r,(2/r)**2))
rk,k=.365,2500; print("16 likeness from groups of 2500, correlation .365: rho",round(rk/(k*(1-rk)+rk),6))

P=lambda x:(1+erf(x/sqrt(2)))/2
for w in (25,50):
  for t in (1,3): print("17 random walk 15% a year touches a line at",w,"within",t,"years:",round(2*(1-P(w/(15*sqrt(t)))),3))
print("18 hold rule at 3.4% a year: 1, 3 and 30 years",3.4,3*3.4,30*3.4)
print("19 GameStop close 347.51 against 19.95:",round(347.51/19.95,1),"; 86% below the peak of 483:",round(.14*483,1),"as a part of 347.51:",round(.14*483/347.51,3))
print("20 likeness by formula (8), and with own views of spread 3:",[round(w*w*m*m/(s*s+w*m*m),4) for w,m,s in ((.1,.15,1),(.5,2,1),(.5,2,3))],"shared parts",.1*.15,.5*2)
print("21 error from the life of a push: 35% a year, 1.5 years:",round(35*sqrt(1.5),1))
c,d=.01,.03; print("22 fund with a last day, fair discount c/(c+d)(1-exp(-(c+d)T)), c=1%, d=3%, T=1,10,inf:",[round(100*c/(c+d)*(1-exp(-(c+d)*T)),1) for T in (1,10,1e9)])
print("23 border 3-2sqrt2 =",round(3-2*sqrt(2),4),"; (sqrt2-1)/2 =",round((sqrt(2)-1)/2,4),"; Table of two states: see check_stops.py")
