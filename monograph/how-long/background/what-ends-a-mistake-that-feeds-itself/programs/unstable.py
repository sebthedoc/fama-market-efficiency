"""Does the standing error of the three rows survive a push of one per cent, up or down, with no correctors at all?"""
import math
for a2 in(.04,.08,.12):
    a1,w,p,k,m=.8,.14,.05,.9,3.;dt=.02
    D=(1-p)/a1+p/a2;n0=1+k/w;b=n0*m/D;E=(1-1/m)/n0
    for push in(1.01,.99):
        F=[push*(1-1/m)*((1-p)/a1)/D,push*(1-1/m)*(p/a2)/D];V=k/w*E
        q=[math.exp(-a*dt) for a in(a1,a2)];qv=math.exp(-w*dt);t=0;first=None;top=0;tops=[]
        while t<900:
            S=sum(F);e=max(0.,S-V)/E;r=b*max(0,1-S)*e*E
            if e==0 and first is None:first=t
            if t>600:top=max(top,e)
            F=[F[0]*q[0]+(1-p)*r*(1-q[0])/a1,F[1]*q[1]+p*r*(1-q[1])/a2];V=V*qv+k*e*E*(1-qv)/w;t+=dt
        print("a2 %.2f push %.2f: error first at 0 after %s years, top after year 600: %.2f"%(a2,push,None if first is None else round(first,1),top))
