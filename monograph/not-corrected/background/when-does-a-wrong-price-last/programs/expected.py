"""Part 3. Correctors who foresee the path; fixed units, lasting and ample money (om=0), a=v=1, b=b0+beta e. Is there, from the held state (B*,e0), a second path on which all expect the end?
Path: e'=y(e-e0) while x>0; it must touch e=vB at the lowest root of G(e)=e(1-F(e))-y(e0-e); after that nobody stakes. Integrated backwards from the touch."""
import numpy as np
def touch(b0,beta,e0,y):
    g=np.linspace(1e-5,e0,20001); G=g*(1-(b0+beta*g)*(1-g))-y*(e0-g); i=np.flatnonzero((G[:-1]<0)&(G[1:]>=0)); return g[i[0]] if len(i) and i[0]>0 else None
def back(b0,beta,e0,y,Bst,dt=.002,T=400):
    e=touch(b0,beta,e0,y)
    if e is None: return None
    B=e; E0=e; f=lambda B,e:(B*((b0+beta*e)*(1-B)-1),y*(e-e0)); P=[(B,e)]
    for i in range(int(T/dt)):
        a=f(B,e);c=f(B-dt/2*a[0],e-dt/2*a[1]);B-=dt*c[0];e-=dt*c[1];P.append((B,e))
        if B<e-1e-6 and i>5: return None                 # stake would be negative before the touch
        if B>=Bst: return e,i*dt,E0,P
        if e0-e<1e-9: return None
    return None
if __name__=="__main__":
    print("b0 beta e0 | e1 B* | R b-a R-(b-a) | y largest with a second path | example at half of that y: e today, time until nobody stakes, error then, largest stake on the way against the held stake")
    for b0,beta,e0 in((.5,4,.19),(.5,4,.3),(.5,6,.15),(.7,5,.1),(.9,3,.1),(.5,4,.5)):
        b=b0+beta*e0;Bst=1-1/b;R=beta*(b-1)/b**2; q=(beta-b0);e1=(q-np.sqrt(q*q-4*beta*(1-b0)))/(2*beta)
        if b*(1-e0)<=1: print(b0,beta,e0,"held level not possible");continue
        lo,hi=1e-3,5.
        if back(b0,beta,e0,lo,Bst,.01) is None: print("%.1f %.0f %.2f | none found at y=.001"%(b0,beta,e0));continue
        for _ in range(16):
            y=(lo+hi)/2
            if back(b0,beta,e0,y,Bst,.01): lo=y
            else: hi=y
        e,t,et,P=back(b0,beta,e0,lo/2,Bst); X=max(B-e for B,e in P)
        print("%.1f %.0f %.2f | %.4f %.4f | %.3f %.3f %.3f | %.4f | %.4f %.1f %.4f %.4f %.4f"%(b0,beta,e0,e1,Bst,R,b-1,R-b+1,lo,e,t,et,X,Bst-e0))
