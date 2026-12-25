"""Where does more wealth speed up / slow down the gap? For each chi/nu, phi: a at the largest rate, that rate,
a where wealth becomes ample, rate there. Also: is e always lower with more wealth?"""
import sys,numpy as np
from pde import march
dl=float(sys.argv[1]);ph=[p for p in (.4,.7,1,1.5,2,3,4,5) if p>1.001*np.sqrt(2*dl)]
o=march(dl,ph,n=241)
print('chi/nu',dl,'break' in o and o['break'] or 'no break')
for p in ph:
    if p not in o: continue
    a,F,S,R,m,g=o[p];x=p/np.sqrt(2*dl) if dl else np.inf;i=R.argmax()
    am=a[(m<.999)] ;pred=x-1-np.log(x) if dl else np.inf
    print(' phi %.1f x %.2f | peak rate %.3f at a=%.2f | ample from a=%.2f (formula %.2f), rate %.3f | max risk S %.2f | e falls in a: %s'%(p,x,R[i],a[i],am.min() if len(am) else np.inf,pred,R[-1],S.max(),bool((np.diff(F)<=1e-9).all())))
