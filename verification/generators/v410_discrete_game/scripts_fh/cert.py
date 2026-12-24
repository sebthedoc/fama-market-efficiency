"""Exact rational check of the coercivity certificate (L=1, r<=1): s=51/50, t=11/25, e=17/200. Leading minors at the worst r (=1 for the even form)."""
from fractions import Fraction as F
def det(M):
    n=len(M)
    return M[0][0] if n==1 else sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n))
s,t,e,r=F(51,50),F(11,25),F(17,200),F(1); g=F(3,8)*t+e
h=2*(F(1,7)-F(2,5)+F(1,3))/9-F(2,15)**2*F(2,3); print("h =",h)
odd=[[1-1/s,F(0),F(0),F(0)],[F(0),F(7,5),F(-3,2),F(3,2)*t],[F(0),F(-3,2),t/h,F(0)],[F(0),F(3,2)*t,F(0),4*e]]
ev=[[1/(s*r)-F(1,3),(1+4*g)/2,(t-F(8,3)*g)/2],[(1+4*g)/2,F(45,8)*t-F(3,4)-r*e,F(2,3)*r*e],[(t-F(8,3)*g)/2,F(2,3)*r*e,1-F(4,9)*r*e]]
for nm,M in (("odd",odd),("even",ev)): print(nm,"leading minors",[str(det([q[:k] for q in M[:k]])) for k in range(1,len(M)+1)],[float(det([q[:k] for q in M[:k]])) for k in range(1,len(M)+1)])
import numpy as np
print("min eigenvalues",np.linalg.eigvalsh(np.array(odd,float))[0],np.linalg.eigvalsh(np.array(ev,float))[0])
