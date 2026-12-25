"""The limit on the area (Section 5): area(e) <= area(F)+q M H0+M F(t)+M(q-1)^+ e(t). One rate, exact fading step, random F, correctors and start."""
import sys,numpy as np
r=np.random.default_rng(3);h=float(sys.argv[1]);w=w2=-9;n=0;big=0
for k in range(400):
    q=r.uniform(.2,3);M=r.uniform(.5,5);H=H0=r.uniform(0,1);F=r.exponential(1);A=AF=0;t=0;x0=r.uniform(0,.9)*(k%3>0)
    if abs(q-1)<.05: continue
    e=min(F,1.) if q>1 else 0
    while t<20:
        if r.random()<h*.5:F=r.exponential(1)
        top=F+q*(H+e) if q>1 else (F+q*H)/(1-q)   # q<1: highest e now; q>1: room at the present e
        if top<=1e-9:break
        if q<1:e=top*(1-x0)
        else:
            e=min(e*(1+h*r.uniform(0,2*q/((q-1)*M)))+h*F,1e9)
            if F+q*(H+e)<e:break                  # no room left: the error must break
        b0=AF+q*M*H0+M*F+M*max(q-1,0)*e;w2=max(w2,(A-b0)/b0)   # at the start of the step: exact
        A+=e*h;AF+=F*h;H-=(H+e)*h/M;t+=h
        b=AF+q*M*H0+M*F+M*max(q-1,0)*e
        w=max(w,(A-b)/b);n+=1
    big+=q>1
print('step %g: %d dates, %d courses with q>1; largest (area-bound)/bound: at the start of a step %.1e, at its end %.4f'%(h,n,big,w2,w))
