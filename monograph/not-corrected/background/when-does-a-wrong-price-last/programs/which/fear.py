"""1. the rule for y->0 against its closed form; 2. largest hazard of a sudden end that a resting error can carry; 3. how the shortfall k/y-e dies out above the border."""
import numpy as np
from border import *
from rule import Gam
c0=(.5,4,.3);e=np.linspace(1e-4,.3,2000);print("closed form y->0: %.4f"%(1-((.5+2*e)*(1-e)).max()))
for y in(.02,.005,.00125,.0003): print("   y=%.5f border %.4f"%(y,Z0((*c0,y))[0]),flush=True)
print("hazard: at error e the hazard that keeps it is y(e0-e)/(e-G(B)), B=1-1/b(e), over e with F(e)>=a, z=0")
for b0,be,e0,y in [(.5,4,.3,.02),(.5,4,.3,.05),(.5,8,.2,.02),(.7,5,.15,.02),(.5,4,.45,.02)]:
    g=np.linspace(1e-3,e0,600);b=b0+be*g;B=1-1/b;ok=(b*(1-g)>=1);e1=g[ok][0];G=Gam(b0,be,e0,y,0.,np.where(ok,B,.01));
    l=np.where(ok,y*(e0-g)/(g-G),np.nan);i=np.nanargmax(l);print("  b0=%g beta=%g k/y=%g y=%g: e1=%.3f, largest hazard %.4f (=%.1f y) at e=%.3f; mean life at least %.0f; at hazard y the error is %.3f, today's fall to %.3f"%(b0,be,e0,y,e1,l[i],l[i]/y,g[i],1/l[i],g[np.nanargmin(abs(l-y))],G[np.nanargmin(abs(l-y))]))
c=cases[1];z=np.linspace(-.27,.25,261)
for s in(.04,.02):
    r=F(c,s,0,100,260,-.27,.25,80.)[60];q=c[2]-r;w=(z>.03)&(z<.13);print("s=%.2f: ln(k/y-e) falls by %.1f per unit of z; sqrt(2y)/s=%.1f"%(s,-np.polyfit(z[w],np.log(q[w]),1)[0],np.sqrt(2*c[3])/s))
