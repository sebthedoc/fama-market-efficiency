"""The inequality 1/R + d > e a'(e) - a(e) against cycles drawn at random (no formula of the note inside the run)."""
import numpy as np
r=np.random.default_rng(5); bad=near=0; n=400
for m in range(n):
    p=r.uniform(.2,4); k=10**r.uniform(-2.5,-.5); d=r.choice([0,10**r.uniform(-3,-.7)]); R=10**r.uniform(0,2.5); e=r.uniform(.2,2)
    def mean(x,u1,u2):
        t=np.minimum(u1/(k*x**p), u2/d if d else np.inf)      # end by the error itself, or the sure end
        return (x*t).sum()/(t+R).sum()
    u1=r.exponential(size=60000);u2=r.exponential(size=60000)
    diff=(mean(e*1.02,u1,u2)-mean(e*.98,u1,u2))/mean(e,u1,u2)
    a=k*e**p; margin=(1/R+d-(p-1)*a)/(1/R+d+a)                 # sign says: higher error, higher mean
    if abs(margin)<.03: near+=1; continue
    if (margin>0)!=(diff>0): bad+=1; print("exception",m,round(margin,3),round(diff,5))
print(n,"random cases;",near,"too near the border to tell;",bad,"exceptions")
