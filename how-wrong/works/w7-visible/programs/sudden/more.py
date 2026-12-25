"""Further numbers of the section: position at a gap over its value at small gaps; border of ample wealth; largest open rate in fade.out and still.out."""
import re
from ample import *
from short import lead
g,chi=3,.02
for w,la in ((.25,.2),(.05,.1)):
    print('w',w,'la',la,'position over its value at small gaps, at gaps .1 .2 .3:',[round(float(solve(e,w,g,chi,la)[0]*w/np.sqrt(2*chi/g)),2) for e in (.1,.2,.3)])
print('border of ample wealth at x=8, l=0,.5,2:',[round(float(8-lead(8.,1e9,l)[0]),2) for l in (0,.5,2)])
w=.25;la=.5
for e in (ebar(w,g,chi,la),.1): print('w .25 la .5 gap %.3f one-day skewness %.2f'%(e,la*e**3/252/((w*w+la*e*e)/252)**1.5))
