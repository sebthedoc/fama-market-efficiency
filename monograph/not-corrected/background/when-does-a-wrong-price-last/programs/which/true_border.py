"""The true flat part of the border: the z1 at which the front of inner.c stands still (halving). Against rule (2) of JOINED_3 (necessary only) and the last z with an ending path."""
import subprocess,sys,numpy as np
from border import Z0,cases,areamax
def run(c,z,nB,nz,R,T):
    o=subprocess.run(["./inner"]+["%.6g"%x for x in(*c,z,nB,nz,R,T)],capture_output=True,text=True).stdout
    if "only one" in o: return None,o
    f=[float(x) for x in o.split("|")[1].split("(")[0].split()];return f,o
def border_(c,lo,hi,nB=80,nz=70,R=12.,T=50.,n=7):
    ends=[None,None]
    for _ in range(n):
        m=(lo+hi)/2;f,o=run(c,m,nB,nz,R,T)
        if f is None:
            up="lasting" in o and float(o.split("lasting")[1].split()[0])<.9*c[2]
        else: up=f[-1]>f[2] if abs(f[-1])<R-.05 else f[-1]>0
        if up: lo=m
        else: hi=m
    return lo,hi
if __name__=="__main__":
    for a in sys.argv[1:]:
        c=cases[int(a)] if len(a)<3 else tuple(float(x) for x in a.split(","))
        r=Z0(c)[0]; res=[]
        for nB,nz in((60,70),(60,180)): res.append(border_(c,r-.03,r+.13,nB=nB,nz=nz,R=min(14,4/np.sqrt(2*c[3])),T=min(60,4/c[3]),n=6))
        print(c,"rule (2) %.3f | front stands still between %.3f and %.3f (70 cells in zeta), %.3f and %.3f (180) | belief dies at zero error below %.3f"%(r,*res[0],*res[1],1-c[0]),flush=True)
