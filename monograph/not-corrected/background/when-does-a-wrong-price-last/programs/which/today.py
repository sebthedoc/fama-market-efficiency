"""Figures as they are (z=0): the largest y (k/y fixed) at which the end wins: true (front of inner.c) and by rule (2) of JOINED_3."""
import numpy as np,sys
from border import areamax
from true_border import run
for a in sys.argv[1:]:
    b0,be,e0=(float(x) for x in a.split(","))
    def true(y):
        R=min(4/np.sqrt(2*y),60);f,o=run((b0,be,e0,y),0,60,60,R,min(2.5/y,400))
        if f is None: return float(o.split("lasting")[1].split()[0])<.9*e0
        return f[-1]>f[2] if abs(f[-1])<R-.05 else f[-1]>0
    def rule(y): return areamax((b0,be,e0,y),0.)[0]<0
    out=[]
    for g in(true,rule):
        lo,hi=1e-3,.6
        if not g(lo): out.append("none found down to .001");continue
        for _ in range(6):
            m=(lo*hi)**.5
            if g(m): lo=m
            else: hi=m
        out.append("%.4f to %.4f"%(lo,hi))
    print("b0=%g beta=%g k/y=%g: the end wins up to y = %s | by rule (2): %s"%(b0,be,e0,*out),flush=True)
