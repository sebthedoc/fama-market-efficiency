"""Numbers of Sections 1 and 12. Linear demand D=1-l/L, L=0.8 sqrt(Sigma); errors in per cent if nobody corrected: 30."""
from math import sqrt
L=.8; V0=900.
print('least error that the payers bear, per cent',round(30*sqrt(1-L*L),2))
for e in (29,28,25,20,18.5,18.1,18,15):
    v=e*e/V0; s=sqrt(1-v); vol=max(0,1-s/L)
    print('root(2k)',e,'| loss per unit of volume / largest',round(s,3),'| volume',round(vol,3),'| error',e if vol>1e-12 and s<L else 30)
print('border 3-2 sqrt 2 =',round(3-2*sqrt(2),4),'| risk aversion 3, cost 1 per cent of wealth a year: life of a mistaken trade in years',round((3-2*sqrt(2))/.03,1))
