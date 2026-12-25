"""Largest mean square of a right estimate where nobody knows (N): b<=g/(4(1-g)) for g>=... check attained: K: estimate wanted sqrt(a)=1/2. Also turning date."""
from math import log,exp
for g in(.2,.5,.8,.9,.99): print(g,"RMS in N at most",round((g/(4*(1-g)))**.5,2))
# attained: in K somebody gives the public exactly est with E_K est^2=1/4=E_K[F est]/2, in N mimicked with b
print("turning date in years, L=25: lesson half in 5,20,100 y (steady rate) at g=.9,.5; error left then")
for H in(5,20,100):
    for g in(.9,.5):
        r=1+25*log(2)/H; print(H,g,round(25*log(r/g)),round(exp(r-g-r*log(r/g)),3))
