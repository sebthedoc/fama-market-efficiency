"""Long-run mean error against om/(L y), and total error of full correction against holding e at e_c. Exact ODE, own program.
(ln W + L e)' = L(y e - om/L) at every date, so L y * sum(e - e_c) = change of ln W + L e."""
import math
def f(F,W,p):
    a,b,K,j,L,y,om=p;e=max(0.,F-L*W);dF=j-a*F+b*e*(1-F/K)
    if F<=L*W and not (dF+om*L*W>0 and F>=L*W*(1-1e-12)): return dF,-om*W,0.
    return dF,W*(-om+L*(y*e-dF))/(1-L*L*W),e
def run(p,F,W,T,h):
    A=0;t=0;pk=0;tb=None
    for i in range(int(T/h)):
        k1=f(F,W,p);k2=f(F+h/2*k1[0],W+h/2*k1[1],p);k3=f(F+h/2*k2[0],W+h/2*k2[1],p);k4=f(F+h*k3[0],W+h*k3[1],p)
        F+=h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);W+=h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
        A+=h/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2]);t+=h;e=max(0.,F-p[4]*W);pk=max(pk,e)
        if e>1e-6 and tb is None: tb=t
    return A,F,W,e,pk,tb
def show(name,p,F,W,T):
    a,b,K,j,L,y,om=p;ec=om/(L*y);E0=max(0,F-L*W)
    for h in (.02,.01):
        A,F1,W1,e,pk,tb=run(p,F,W,T,h);idn=ec*T+(math.log(W1/W)+L*(e-E0))/(L*y)
        print(f"{name:34s} T={T} h={h}: mean e {A/T:.4f}, e_c {ec:.4f}, sum of e {A:.2f}, by the identity {idn:.2f}, last e {e:.4f}, top {pk:.3f}, back at {tb}")
# a,b,K,j,L,y,om
show('swing for ever',(.2,.8,2.,.02,.4,.5,.05),.5,1.,1000)
show('swing for ever',(.2,.8,2.,.02,.4,.5,.05),.5,1.,2000)
P=(.1,.2,1.,1e-4,.9,.2,.01)
show('full correction, then relapse',P,.3,2.,1200)
show('full correction, then relapse',P,.3,2.,3000)
ec=P[6]/(P[4]*P[5]);Fs=(P[3]+P[1]*ec)/(P[0]+P[1]*ec/P[2]);show('held at e_c from the start',P,Fs,(Fs-ec)/P[4],1200)
show('correctors die out',(.1,.2,1.,0.,.9,.04,.03),.4,.01,1500)
