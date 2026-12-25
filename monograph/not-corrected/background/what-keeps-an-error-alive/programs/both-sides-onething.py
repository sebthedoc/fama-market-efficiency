"""A mistake that starts in ONE of N things. Each believer buys a fixed amount of one thing; b believers a year per unit of that thing's error; give up at a.
Correctors: d e - e' = L V x, V = I + r 11'. On the stable path e=theta F in each direction, theta the root below 1 of b th^2-(a+d+l)th+l=0, l=L (difference) or L(1+Nr) (level).
Check: matrix ODE integrated directly from the vector rule against the two directions."""
import numpy as np
a,d,L,r=.05,.04,.1,.25
def th(b,l):
    B=a+d+l;return (B-np.sqrt(B*B-4*b*l))/(2*b)
for N in(5,20,100):
  for ratio in(1.0,1.2,1.5):
    b=ratio*a;l1=L*(1+N*r);t0,t1=th(b,L),th(b,l1);g0,g1=b*t0-a,b*t1-a
    J=np.ones((N,N))/N;Th=t0*(np.eye(N)-J)+t1*J
    F=np.zeros(N);F[0]=1;h=.01;out=[]
    V=np.eye(N)+r*N*J
    for i in range(20001):
        t=i*h
        if t in(0.,50.,100.,200.):
            e=Th@F;edot=Th@(b*e-a*F);res=np.abs(d*e-edot-L*V@(F-e)).max()/np.abs(e).max()
            out.append('%d y: own %.3f, each other %.3f, all %.2f (rule off by %.0e)'%(t,e[0],e[1],e.sum(),res))
        F=F+h*(b*(Th@F)-a*F)
    print('N=%d b/a=%.1f borders %.2f / %.2f, growth a year: difference %+.4f level %+.4f\n   '%(N,ratio,1+d/L,1+d/l1,g0,g1)+'\n   '.join(out))
