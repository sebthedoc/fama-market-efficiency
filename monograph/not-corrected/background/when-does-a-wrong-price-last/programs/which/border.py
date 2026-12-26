"""The border between lasting and ending when chance is small. Marching (sel.c) from above and from below for falling s; the border is read as the z where
the curves for s and s/2 cross (on either side they move apart, towards k/y or towards the ending path). Against the equal-area rule."""
import numpy as np,subprocess,sys,os
XC=float(os.environ.get('XC','9'));S1=float(os.environ.get('S1','0'))
from rule import Gam
def F(c,s,up,nB,nz,z0,z1,T,X=XC):
    o=subprocess.run(["./sel"]+[str(x) for x in (*c,s,X,nB,nz,z0,z1,T,int(up),S1)],capture_output=True).stdout
    return np.frombuffer(o).reshape(nB+1,nz+1)
def areamax(c,z,X=XC,Bs=np.linspace(.01,.9,446)):
    b0,be,e0,y=c;G=Gam(b0,be,e0,y,z,Bs)
    if G is None: return np.inf,np.nan
    G=np.maximum(G,Bs-X);h=np.minimum(Bs,e0);A=np.where(h-G<1e-3,-np.inf,(h-G)*((b0+be*(h+G)/2)*(1-Bs)-1+z));A=np.where(np.isnan(A),-np.inf,A);i=np.argmax(A);return A[i],Bs[i]
def Z0(c,X=XC):
    """the smallest z with area>=0 at some share: scan upwards, then halve the step (area is not monotone further up, where the ending path itself is lost)"""
    z=-1.5
    while areamax(c,z,X)[0]<0: z+=.02
    lo,hi=z-.02,z
    for _ in range(12):
        m=(lo+hi)/2
        if areamax(c,m,X)[0]>=0: hi=m
        else: lo=m
    return hi,areamax(c,hi,X)[1]
cases=[(.5,4,.3,.02),(.5,4,.3,.1),(.5,8,.2,.05),(.7,5,.15,.05),(.5,6,.4,.1),(.5,8,.2,.2)]
if __name__=="__main__":
    k=int(sys.argv[1]);c=cases[k];b0,be,e0,y=c;Z,Bm=Z0(c);e=np.linspace(1e-4,e0,999)
    print(c,'at most X=%g staked'%XC if XC<9 else '',"| a rest exists for z>%.3f | rule: border %.4f, set at the share %.2f | for y->0 %.3f"%(1-((b0+be*e)*(1-e)).max(),Z,Bm,1-((b0+be*e/2)*(1-e)).max()),flush=True)
    if len(sys.argv)>2:
        w=float(sys.argv[2]);T=6/y;nB,nz=int(sys.argv[3]),int(sys.argv[4]);z0,z1=1-((b0+be*e)*(1-e)).max()-w,Z+.2;z=np.linspace(z0,z1,nz+1);old=None;Bs=[round(Bm*nB)/nB,min(.9,1.5*Bm),.7]
        for s in map(float,sys.argv[5:]):
            u=F(c,s,1,nB,nz,z0,z1,T);d=F(c,s,0,nB,nz,z0,z1,T);R=[(u+d)[round(b*nB)]/2 for b in Bs];t=" s=%.4f marches differ %.0e, for shares from %.2f up %.0e"%(s,np.max(u-d),Bs[0],np.max((u-d)[round(Bs[0]*nB):]))
            if old: 
                t+=" crossing with the one before, by shares %s:"%np.round(Bs,2)
                for r,o in zip(R,old):
                    q=(r-o);i=np.flatnonzero((q[:-1]<0)&(q[1:]>=0));t+=" "+(" ".join("%.4f"%z[j] for j in i) or "none")
            old=R;print(t,flush=True)
