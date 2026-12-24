"""Assertions behind the numbers quoted in discrete_capacity_game.tex. Floating point; no error bounds.
Recomputes the cheap parts and reads the saved logs in out/ for the long backward inductions."""
import re,subprocess,sys,numpy as np
import one_two_state as T, ct2
from ct2 import a,m
fails=0
import os
if not os.path.exists("gauss"): sys.exit("gauss is missing; in this directory run: clang -O3 -ffast-math -o gauss gauss.c -lm")
def ck(n,c,x=""):
    global fails; fails+=not c; print(("ok   " if c else "FAIL ")+n,x)
# 1 two-point value, one period
g=0;mon=-1
for l in (0,.5,1,2,4):
    for K in (.01,.1,.3162,.6,.9,1.1,1.5):
        d,x,b=T.solve(l,K); r=T.best_dev(l,K,d,x,b); g=max(g,r[0],r[1])
        t=np.linspace(1e-6,60,3000); mon=max(mon,np.diff([T.H(q,l,K)[0] for q in t]).max())
        if K>=max(2*T.sg(l),2*T.sg(-l)): ck("no trade l=%g K=%g"%(l,K),d==0)
        else: ck("root l=%g K=%g"%(l,K),abs(d*d-T.H(d*d,l,K)[0])<1e-9 and abs(x-b-d)<1e-9)
ck("one period: best of 20001 orders gains nothing",g<1e-9,g); ck("H nonincreasing",mon<=1e-12,mon)
# 2 free boundary
for kap,sf,G in ((.2**.5,"",.475783),(.2,"_k2",.571980)):
    X=np.load("out/fb_root%s.npy"%sf); ck("free-boundary residual kappa=%.4f"%kap,max(map(abs,ct2.resid(X,kap)))<1e-8 and abs(X[0]-G)<1e-6,X)
    o,s,t=ct2.resid(X,kap,True); r=np.linspace(2e-3,X[2],4000); gh,D,w=s.sol(r); sl=2*m*r*r-kap-gh*r*w
    ck("  waiting type inequality both sides",sl.max()<1e-7 and sl.min()>-2*kap,(sl.min(),sl.max()))
    ck("  g>0, g/sqrt(1-p)->sqrt(2a)",gh.min()>0 and abs(gh[0]-(2*a)**.5)<5e-3,gh[0])
    # residual of the high type's equation by independent finite differences in p
    p=1-r*r; W1=-w; dW=np.gradient(W1,p); g_=gh*r; res=.5*g_**2*dW+((a/2)*(1-2*p)+g_**2/p)*W1-(a/2)*D-X[0]
    ck("  dynamic programming equation, high type, finite differences",abs(res[50:-50]).max()<1e-3,abs(res[50:-50]).max())
G0=[ct2.frictionless(.65346488)]; ck("centred value 0.44682",abs(G0[0])<1e-5 and abs((1-.2**.5/m)*.65346488-.44682)<1e-5)
# 3 logs
tx=lambda f:open("out/"+f).read()
for f in ("F.25_k1.txt","F.25_k2.txt","F.0625_k2.txt","W_h16_k1.txt"):
    q=re.search(r"max gain ([\d.e+-]+), bad nodes (\d+)",tx(f)); ck("two-sided check "+f,float(q[1])<1e-12 and q[2]=="0",q[0])
q=re.search(r"max gain ([\d.e+-]+), bad nodes (\d+)",tx("W_h64_k1.txt")); ck("h=1/64 pure profile FAILS as reported",.15<float(q[1])<.2,q[0])
ck("best reply to it earns 0.4905",abs(float(re.findall(r"rule ([\d.]+)",tx("D_h64.txt"))[-1])-.4905)<1e-3)
for f,n in (("stat2.out",0),("stat2_k2.out",0)):
    q=re.search(r"Pi\(from law\)=([\d.]+) Gamma=([\d.]+).*E lam\^2=([\d.]+) vs 2a\(2-V\)=([\d.]+)",tx(f)); ck("invariant-law identities "+f,abs(float(q[1])-float(q[2]))<1e-5 and abs(float(q[3])-float(q[4]))<2e-5,q.groups())
o=subprocess.run(["./gauss","1","1","0.4472135955","385","209","1e-9"],capture_output=True,text=True).stdout
Pi=float(re.search(r"Pi=([\d.]+)",o)[1]);V=float(re.search(r"Vbar=([\d.]+)",o)[1]); ck("Gaussian N=1 surplus 0.43187 and budget bound",abs(Pi-.43187)<1e-5 and Pi<(2-V)**.5,(Pi,(2-V)**.5))
ck("eight starts agree",all(float(z)<1e-8 for z in re.findall(r"limit ([\d.e+-]+)",tx("multistart.out"))))
print("failures:",fails); sys.exit(fails>0)
