"""Leading order (small borrowing): r_T=(1-r)(1/a+r) from r1=1/(1+T1) where wealth is just ample, against the full equation."""
import numpy as np
from scipy.optimize import brentq
from pde import march
def lead(x,a):
    if x<=1: return 1.
    if a>=x-1-np.log(x): return 1/(1+np.log(x))
    x1=brentq(lambda s:s-1-np.log(s)-a,1,1e6);r1=1/(1+np.log(x1));q=(r1+1/a)/(1-r1)*(x/x1)**(1+1/a)
    return (q-1/a)/(1+q)
A=[.1,.3,1,2,4,8]
for dl in (.0005,.02):
    ph=[x*np.sqrt(2*dl) for x in (2,5,10)];o=march(dl,ph,n=241)
    for x,p in zip((2,5,10),ph):
        a,F,S,R,m,g=o[p];print('chi/nu',dl,'x',x,'leading',[round(float(lead(x,s)),3) for s in A],'full',[round(float(np.interp(np.log(s),np.log(a),R)),3) for s in A])
