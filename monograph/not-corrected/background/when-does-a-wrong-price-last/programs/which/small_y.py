"""k/y fixed, y falling: rule (2) tends to the closed form (3); the true border goes on to a-b(0)."""
import numpy as np,sys
from border import Z0,areamax
from true_border import run
b0,be,e0=(float(x) for x in sys.argv[1].split(","));e=np.linspace(1e-4,e0,999);c3=1-((b0+be*e/2)*(1-e)).max()
for y in map(float,sys.argv[2:]):
    c=(b0,be,e0,y);r=Z0(c)[0];lo,hi=r-.02,1-b0;R=4/np.sqrt(2*y);T=min(2.5/y,400)
    for _ in range(5):
        m=(lo+hi)/2;f,o=run(c,m,60,60,R,T)
        up=(float(o.split("lasting")[1].split()[0])<.9*e0) if f is None else (f[-1]>f[2] if abs(f[-1])<R-.05 else f[-1]>0)
        if up: lo=m
        else: hi=m
    print("b0=%g beta=%g k/y=%g y=%.4f: rule (2) %.3f [limit (3) %.3f]; true border between %.3f and %.3f; belief dies at zero error below %.3f"%(b0,be,e0,y,r,c3,lo,hi,1-b0),flush=True)
