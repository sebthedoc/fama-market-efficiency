"""Certificate for condition (H) at every rent, exact rational arithmetic. Units q=1: x=T*^2/q, s=S T*/q, theta=1/s.
For a function psi (continuous, quadratic in a on each segment) the lemma on test functions with phi=psi/s gives g(S)/S <= sup_a P,
  P = (1-a-D psi)^2/2 + theta*( 2a psi + int_{-a}^a psi - x*(D(1-a)psi + D^2 psi'/2) ),  D=1-a^2.
P is bilinear in (theta,x), so its maximum over a box is at the corners; k(x) falls in x. On each segment P is a polynomial
of degree 8 in a; its largest Bernstein coefficient is an upper bound. All of this is exact (Fractions). k(x_hi) is bounded
from below by the series of K0 in interval arithmetic. The guess for psi comes from a floating-point solver; it need not be right.
Region left by the analytic part: 0<x<=100, s>=max(4,2x), and s<=sbar(x) where (2+ln 4s)/s >= k(x)."""
import numpy as np,sys,time
from fractions import Fraction as F
from math import comb,log
from mpmath import iv,mpf,mp
iv.dps=50
def klow(x):   # rational lower bound of k=K0/(K0+K1) at eta=1/x
    e=iv.mpf(x.denominator)/x.numerator;g=iv.mpf(['0.57721566490153286060651209008240','0.57721566490153286060651209008241'])
    t=e*e/4;I0=iv.mpf(0);I1=iv.mpf(0);U=iv.mpf(0);H=iv.mpf(0);c=iv.mpf(1);n=80
    for j in range(n):
        if j:c=c*t/(j*j);H=H+iv.mpf(1)/j
        I0+=c;U+=c*H;I1+=c*e/2/(j+1)
    tail=c*t*8*iv.mpf([0,1])   # terms fall faster than a factor 2 here (t<=4, j>=80), H_j<8 on the part that counts
    I0+=tail;U+=tail;I1+=tail*e
    K0=-(iv.log(e/2)+g)*I0+U;K1=(1/e-I1*K0)/I0;k=K0/(K0+K1)
    assert K0.a>0 and K1.a>0 and k.delta<mpf(10)**-12
    return F(int(mp.floor(k.a*2**40)),2**40)
def guess(x,s,n=701,h0=None):   # floating point best reply, q=1/2, C=sqrt(x/2), S=s/(2C)
    q=.5;C=np.sqrt(x*q);S=s*q/C;L=np.arcsinh((4+8*C*C)/q)+3+np.log(1+s);l=np.linspace(-L,L,n);h=l[1]-l[0];p=np.tanh(l/2)
    I=np.arange(n);D=np.zeros((n,n));D2=np.zeros((n,n));i=I[1:-1]
    D[i,i+1]=.5/h;D[i,i-1]=-.5/h;D2[i,i+1]=D2[i,i-1]=1/h**2;D2[i,i]=-2/h**2
    D[0,0]=-1/h;D[0,1]=1/h;D[-1,-1]=1/h;D[-1,-2]=-1/h
    wt=1/(1+2*q*np.cosh(l)+C*C);base=2*C*C*D2+np.diag(2*C*C-2*q*np.sinh(l))@D-q*np.eye(n)+q*np.eye(n)[::-1];z=np.zeros(n+1)
    for Sc in np.geomspace(min(S,.05/C),S,14):
        for it in range(60):
            v,g=z[:-1],z[-1];y=1-p+2*C*(D@v);J=np.zeros((n+1,n+1));r=np.append(wt*(base@v+Sc/2*y*y-g),v[n//2])
            J[:n,:n]=wt[:,None]*(base+(Sc*y*2*C)[:,None]*D);J[:n,n]=-wt;J[n,n//2]=1
            dz=np.linalg.solve(J,-r);z+=dz
            if np.abs(dz).max()<1e-9*(1+np.abs(z).max()):break
    return l,-2*C*(D@z[:-1])*np.cosh(l/2)**2,z[-1]/S
def nodes(l,psi,s,step=.16):
    Lm=np.log(8*s+40)+2.5;m=int(np.ceil(Lm/step));lam=np.linspace(0,Lm,m+1)[1:]
    a=[F(int(round(np.tanh(u/2)*2**24)),2**24) for u in lam];assert a[-1]<1
    A=[F(-1)]+[-t for t in a[::-1]]+[F(0)]+a+[F(1)];f=lambda u:F(int(round(float(np.interp(u,l,psi))*2**14)),2**14)
    P=[F(int(s))]+[f(-u) for u in lam[::-1]]+[f(0)]+[f(u) for u in lam]+[f(lam[-1])];n=len(A)-1
    Q=[f(2*np.arctanh(float((A[i]+A[i+1])/2))) for i in range(n)];Q[0]=(P[0]+P[1])/2;Q[-1]=P[-1];return A,P,Q
def mul(u,v):
    w=[F(0)]*(len(u)+len(v)-1)
    for i,a in enumerate(u):
        for j,b in enumerate(v):w[i+j]+=a*b
    return w
def bern(c,n=8):
    c=c+[F(0)]*(n+1-len(c));return [sum(F(comb(i,j),comb(n,j))*c[j] for j in range(i+1)) for i in range(n+1)]
def pieces(A,P,Q):
    """Bernstein coefficients on each segment of A0=(..)^2/2, B=2a psi+M, Cx=-(D(1-a)psi+D^2 psi'/2)."""
    n=len(A)-1;out=[];cum=[F(0)]
    for i in range(n):cum.append(cum[-1]+(A[i+1]-A[i])*(P[i]+4*Q[i]+P[i+1])/6)
    for i in range(n):
        j=n-1-i;h=A[i+1]-A[i];assert A[j+1]==-A[i] and A[j]==-A[i+1]
        a=[A[i],h];ps=[P[i],4*Q[i]-3*P[i]-P[i+1],2*P[i]+2*P[i+1]-4*Q[i]];sl=[ps[1]/h,2*ps[2]/h];
        pj=[P[j+1],4*Q[j]-3*P[j+1]-P[j],2*P[j]+2*P[j+1]-4*Q[j]];D=[1-A[i]**2,-2*A[i]*h,-h*h];om=[1-A[i],-h]
        # M(a)=Psi(a)-Psi(-a); with a=A[i]+h t, -a=A[j+1]-h t
        Ps=[cum[i]]+[h*ps[t]/(t+1) for t in range(3)];Pm=[cum[j+1]]+[-h*pj[t]/(t+1) for t in range(3)]
        d=mul(D,ps);y=[(om+[F(0)]*4)[t]-d[t] for t in range(5)];y2=[c/2 for c in mul(y,y)]
        B=[2*u for u in mul(a,ps)];B=[B[t]+Ps[t]-Pm[t] for t in range(4)]
        C1=mul(d,om);C2=mul(mul(D,D),sl);C=[-(C1[t]+C2[t]/2) for t in range(6)]
        out.append((bern(y2),bern(B),bern(C)))
    return out
def bound(pc,th,x):return max(a+th*(b+x*c) for A,B,C in pc for a,b,c in zip(A,B,C))
def run(x0,x1):
    k=klow(x1);s=max(F(4),2*x0);out=[];fac=2.
    ok=lambda s:s>=F(1,4) and F(2)+F(int(np.ceil((log(float(4*s))+1e-9)*2**30)),2**30)<k*s
    while not ok(s):
        while True:
            s2=F(int(np.ceil(float(s)*fac*16)),16);l,ps,J=guess(float(x0+x1)/2,float(s2))
            pc=pieces(*nodes(l,ps,float(s2)));b=max(bound(pc,t,x) for t in (1/s,1/s2) for x in (x0,x1))
            if b<k:break
            fac=1+(fac-1)/2
            if fac<1.02:return 'FAIL x in [%s,%s] s=%.3f bound %.5f k %.5f float J %.5f'%(x0,x1,float(s),float(b),float(k),J)
        out.append((float(s),float(s2),float(b/k)));s=s2;fac=min(2.,fac*1.2)
    return 'ok x in [%.4f,%.4f] k>=%.5f  boxes %d  s from %.2f to %.2f  largest bound/k %.4f'%(float(x0),float(x1),float(k),len(out),out[0][0] if out else 0,float(s),max([o[2] for o in out],default=0))
if __name__=='__main__':
    part,n=int(sys.argv[1]),int(sys.argv[2])
    xs=[F(0),F(1,4)]
    while xs[-1]<100:xs.append(min(F(100),F(int(round(float(xs[-1])*(1.15 if xs[-1]<4 else 1.06)*64)),64)))
    for i in range(part,len(xs)-1,n):print(i,run(xs[i],xs[i+1]),flush=True)
