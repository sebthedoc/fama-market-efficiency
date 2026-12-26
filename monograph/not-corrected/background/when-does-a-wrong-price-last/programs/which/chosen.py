"""For the markets of the table in Section 5 (y at half of the largest y with an ending path) and the six of the table in Section 6:
is there an ending path at z=0, and which path does the average rule leave when chance is very small? a=v=1, fixed units, ample money.
Ending path at z=0: a start eps<e0 of e'=y(e-e0) from the resting share meets the share (the test given after Theorem 5.2)."""
import numpy as np
from border import Z0
def ends(b0,be,e0,y):
    B0=1-1/(b0+be*e0)
    for eps in np.linspace(.002,e0*.999,160):
        B,e,dt=B0,eps,.005
        while e>0:
            g=lambda B,e:B*((b0+be*e)*(1-B)-1)
            u=B+dt/2*g(B,e);em=e+dt/2*y*(e-e0);B+=dt*g(u,em);e+=dt*y*(em-e0)
            if B<=e: return True
    return False
if __name__=="__main__":
  for c in [(.5,4,.19,.1115),(.5,4,.3,.0385),(.5,6,.15,.045),(.7,5,.1,.036),(.9,3,.1,.007),(.5,4,.5,.019),(.5,4,.3,.02),(.5,4,.3,.1),(.5,8,.2,.05),(.7,5,.15,.05),(.5,6,.4,.1),(.5,8,.2,.2)]:
    Z=Z0(c)[0];p=ends(*c);print(c,"ending path at z=0:",p,"| rule: border %.3f ->"%Z,"the end" if Z>0 else "the rest",flush=True)
