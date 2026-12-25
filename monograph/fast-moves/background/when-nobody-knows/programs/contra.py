"""One who knows that nobody knows and bets against the price; belief in K near 1. S=T=spread of F=1, k=tau^-1/2.
They pay kN a^2/2 for speed and fear risk (exponential utility, coefficient c in units 1/(spread of F x S root T)).
Certainty value V = q11 M^2 + 2 q12 M x + q22 x^2 + const, x = holding; F is independent of everything in N.
Exact: V_t + max_a[-M a - kN a^2/2 + m V_M a + V_x a] + m^2/2 (V_MM - c V_M^2) = 0, V(T) = -c x^2/2."""
import numpy as np
def run(tau,ratio,c,n=4000):
    k=tau**-.5; kN=ratio*k; s=2/(1+(1+4*tau)**.5); m=s/k; dt=1/n
    def f(q):
        a,b,d=q; u=-1+2*m*a+2*b; v=2*m*b+2*d      # a* = (u M + v x)/kN
        return np.array([-(u*u/(2*kN))+2*c*m*m*a*a, -(u*v/(2*kN))+2*c*m*m*a*b, -(v*v/(2*kN))+2*c*m*m*b*b]),u/kN,v/kN
    q=np.array([0,0,-c/2.]); Q=[q]
    for i in range(n):                              # backwards, midpoint
        g=f(q)[0]; q=q-dt*f(q-dt/2*g)[0]; Q.append(q)
    Q=Q[::-1]; A=B=C=0.; W=0.                      # E M^2, E M x, E x^2
    half=0
    for i in range(n):
        _,u,v=f(Q[i])
        def g(A,B,C): return 2*m*(u*A+v*B)+m*m, m*(u*B+v*C)+u*A+v*B, 2*(u*B+v*C)
        h=g(A,B,C); z=(A+dt/2*h[0],B+dt/2*h[1],C+dt/2*h[2]); h=g(*z)
        W+=dt/2*(u*u*z[0]+2*u*v*z[1]+v*v*z[2])
        A+=dt*h[0];B+=dt*h[1];C+=dt*h[2]
        if i==n//2: half=A**.5
    return half,A**.5,(1-s)**.5,W,C**.5,m,s,k
print("check c=0: tau, formula, program (error at T), trace formula, program")
for tau in(2,20,100):
    h,e,no,W,x,m,s,k=run(tau,1,0); r=m/k
    print(tau,round(((1-s)/(1+r))**.5,4),round(e,4),round(.5*(np.log(1+r)-r/(1+r)),4),round(W,4))
print("\ntau kN/k fear  error at T/2, at T, without them, share left, trace at most, holding at T (sd)")
for tau in(2,20,100):
    for ratio in(1,3,10):
        for c in(0,1,3,10,30):
            h,e,no,W,x,*_=run(tau,ratio,c); print(f"{tau:4} {ratio:3} {c:3}   {h:.2f} {e:.2f} {no:.2f}  {e/no:.2f}  {W:.3f}  {x:.2f}")
