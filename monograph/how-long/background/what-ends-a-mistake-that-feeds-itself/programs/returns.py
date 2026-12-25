"""Course of the error for the figure: pool that runs out, two kinds of believers, prompt units, no correctors after the first end."""
import math
a1,a2,w,p,k,m=.8,.08,.14,.05,.9,3.; dt=.01
D=(1-p)/a1+p/a2; n0=1+k/w; b=n0*m/D; P=1.; E=(1-1/m)/n0
F=[P*(1-1/m)*((1-p)/a1)/D, P*(1-1/m)*(p/a2)/D]; V=k/w*E
# the standing error is pressed to the value once and held there until units outweigh belief (bill near 0)
q=[math.exp(-a*dt) for a in(a1,a2)]; qv=math.exp(-w*dt); hold=True; out=[(-20,1.),(0,1.),(0,0.)]; t=0;n=0;last=0
while t<175:
    S=sum(F)
    if hold and S<=V: hold=False; print("% nobody needed after",round(t,2))
    e=0. if hold else max(0.,S-V); r=b*max(0,1-S/P)*e
    F=[F[0]*q[0]+(1-p)*r*(1-q[0])/a1, F[1]*q[1]+p*r*(1-q[1])/a2]; V=V*qv+k*e*(1-qv)/w
    t+=dt;n+=1
    v=e/E
    if (v>0 and n%12==0) or (v>0)!=(last>0) : out.append((round(t,2),round(v,3)))
    last=v
    if v==0 and n%500==0: out.append((round(t,2),0))
print(" ".join("(%g,%g)"%c for c in out))
