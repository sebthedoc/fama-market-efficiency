"""(a-r-b)*area(e) <= F0 + out + (a-r)qM(H0+N) + ((a-r)M-1)F + (a-r)M(q-1)^+ e, in one unbroken stretch.
dF=-aF+rF+be+j, dH=-(H+e)/M dt+dN, 0<=e<=F+q(H+e). Then the steady error against the formula."""
import numpy as np
r_=np.random.default_rng(12);h=.01;w=-9;n=0
for k in range(300):
    a=r_.uniform(.1,1.5);tot=r_.uniform(0,.97)*a;r=tot*r_.uniform();b=tot-r;q=r_.uniform(.1,.95) if k%2 else r_.uniform(1.05,1.8);M=r_.uniform(.3,8);cap=r_.uniform(3,30)
    F0=F=1.;H0=H=r_.uniform(0,.5);A=out=N=0.;e=0.;c=r_.uniform(0,.7)*(k%3>0);j=r_.uniform(0,.5)*(k%5>1);g=r_.uniform(-.1,.3);s=r_.uniform(0,.3)
    for i in range(int(40/h)):
        room=F+q*H
        if q<1:e=min(max(0,room/(1-q))*(1-c*(np.sin(i*h)>0)),cap)
        else:
            e=min(max(e,.5)*(1+h*r_.uniform(0,2)),cap)
            if room+(q-1)*e<0:e=0.
        if room+(q-1)*e<-1e-12:break
        rhs=F0+out+(a-r)*q*M*(H0+N)+((a-r)*M-1)*F+(a-r)*M*max(q-1,0)*e
        w=max(w,((a-r-b)*A-rhs)/(1+abs(rhs)));n+=1
        dN=g*h+s*h**.5*r_.normal();A+=e*h;F+=h*(-a*F+r*F+b*e+j);out+=j*h;H+=-h*(H+e)/M+dN;N+=dN
print('%d dates, largest (left-right)/(1+|right|) %.1e'%(n,w))
for a,r,b,q,M,j,g in[(.5,.2,.2,.8,2,0,.05),(.2,0,.1,.6,20,0,.03),(.5,.1,.1,.5,3,.05,0),(.3,.1,.1,.8,2,.02,.02)]:
    F=H=0.
    for i in range(40000):
        e=(F+q*H)/(1-q);F+=h*(-a*F+r*F+b*e+j);H+=h*(-(H+e)/M+g)
    print('steady error %.4f, formula %.4f'%(e,(j/a+(1-r/a)*q*M*g)/(1-(r+b)/a)))
print('news a year needed for a mean error of 0.5 (logarithm), by strength and successors')
for S in(1.2,1.7,8,12,20):print(S,' '.join('n=%.2f: %.1f%%'%(m,100*(1-m)*.5/S) for m in(0,.5,.9,.95)))
print('\nAny way of forgetting: G(age), years carried D, talk r, price b, outside j, news g')
h=.05;n=1600;s=np.arange(n)*h;w=-9.
for k in range(60):
    p=r_.uniform(.5,3);t0=r_.uniform(.5,5);life=r_.uniform(3,25);G=(1+s/t0)**-p*np.exp(-s/life);D=G.sum()*h
    tot=r_.uniform(0,.95)/D;r=tot*r_.uniform();b=tot-r;q=r_.uniform(.1,.95);M=r_.uniform(.3,6);j=r_.uniform(0,.3)*(k%2);g=r_.uniform(0,.1);c=r_.uniform(0,.6)*(k%3>0)
    new=np.zeros(n);new[0]=1/h;H=A=AF=Out=N=0.;rhsmax=0
    for i in range(n):
        F=h*new[:i+1]@G[i::-1] if i else 1.
        e=max(0,(F+q*H)/(1-q))*(1-c)
        if F+q*H<0:break
        rhs=D*(1+Out)+(1-r*D)*(q*M*N+M*F)
        w=max(w,((1-(r+b)*D)*A-rhs)/(1+rhs))
        A+=h*e;Out+=h*j;H+=-h*(H+e)/M+g*h;N+=g*h
        if i+1<n:new[i+1]=r*F+b*e+j
print('60 markets, largest (left-right)/(1+right) %.1e'%w)

# units: 0<=e<=F+qS-U, dU>=k e; k*area <= F+qY+(q-1)^+ e
h=.01;w=-9.
for k_ in range(200):
    a=r_.uniform(.1,1.5);b=a*r_.uniform(.5,2.5);q=r_.uniform(.1,.95);M=r_.uniform(.3,8);k=r_.uniform(.01,1);Fm=r_.uniform(2,20);F=1.;H=Y=U=A=0.;c=r_.uniform(0,.6)*(k_%3>0)
    for i in range(4000):
        if F+q*H-U<0:break
        e=(F+q*H-U)/(1-q)*(1-c)
        rhs=F+q*Y;w=max(w,(k*A-rhs)/(1+abs(rhs)))
        dN=.05*h+.2*h**.5*r_.normal();A+=h*e;U+=h*k*e;F+=h*(-a*F+b*e*max(0,1-F/Fm));H+=-h*(H+e)/M+dN;Y+=-h*Y/M+dN
print('units: 200 markets, largest (left-right)/(1+|right|) %.1e'%w)
