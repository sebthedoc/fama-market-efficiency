"""Uncertainty left at T in K for J who know: Sigma' = -tau J^2 b^2 Sigma^2, a' = b(2(J-1)-(2J-1)b), b = 1/(1+tau J Sigma a), Sigma(0)=1, a(1)=0."""
def back(ST,J,tau,n=4000):
    S,a=ST,0.; h=-1./n
    f=lambda S,a:(lambda b:(-tau*J*J*b*b*S*S,b*(2*(J-1)-(2*J-1)*b)))(1/(1+tau*J*S*a))
    for _ in range(n):
        k=f(S,a);l=f(S+h/2*k[0],a+h/2*k[1]);p=f(S+h/2*l[0],a+h/2*l[1]);q=f(S+h*p[0],a+h*p[1])
        S+=h/6*(k[0]+2*l[0]+2*p[0]+q[0]);a+=h/6*(k[1]+2*l[1]+2*p[1]+q[1])
        if S>1e3 or a<-.5: return 1e9
    return S
for J in(1,2,5):
    lo,hi=0.,1.
    for _ in range(40):
        m=(lo+hi)/2
        if back(m,J,1.)>1:hi=m
        else:lo=m
    print("J",J,"tau 1 left at T:",round(lo,4))
