# Checks for JOIN.md. Pure Python, one process, fixed seeds.
import math, random
F=lambda x:0.5*math.erfc(-x/math.sqrt(2))
def Finv(p):
    a,b=-12.,12.
    for _ in range(100):
        c=(a+b)/2
        if F(c)<p:a=c
        else:b=c
    return (a+b)/2
def simpson(f,a,b,n):
    h=(b-a)/n
    return h/3*(f(a)+f(b)+sum((4 if i%2 else 2)*f(a+i*h) for i in range(1,n)))
d,s=0.04,0.10
print("A. least wait of a capped bonus ((z_a+z_b) s/delta)^2, d=.04 s=.10")
for al,be in ((.05,.5),(.05,.8),(.2,.5),(.01,.5)):
    z=-Finv(al)+Finv(be)
    print(al,be,[(eG,round((z*s/(d*(1-1/eG)))**2,1)) for eG in (1.2,2,math.e,1e9)])
print("B. mean of the unbiased settlement y_T, in units of the value (should be 1)")
def mills(u):  # (1-F(u))/f(u)
    if u>25: return 1/u-1/u**3+3/u**5
    return 0.5*math.erfc(u/math.sqrt(2))*math.sqrt(2*math.pi)*math.exp(u*u/2)
for T in (1,5,17):
  for de in (0,.02,.035):
    r=math.sqrt(T)/s
    # Z/T = de + s n/sqrt T ; the integrand has a shifted normal peak: integrate on a wide range
    f=lambda n:r*mills((d-de)*r-n)*math.exp(-n*n/2)/math.sqrt(2*math.pi)
    c=(d-de)*r; N=30.
    tail=math.exp(c*c/2-c*N)   # beyond N the integrand is exp(c^2/2-c n) up to 1e-100
    print(T,de,"body",round((d-de)*simpson(f,-12,N,20000),6),"tail",round(tail,6),"sum",round((d-de)*simpson(f,-12,N,20000)+tail,6))
print("C. capped-second-moment: E y^2/value^2 with the integral over payout dates cut at H (T=17, delta=0)")
def ratio2(H,T,y,n=400):
    # E f_H^2 / (1/y)^2, yield y=d-delta
    h=H/n; tot=0
    w=[1 if i in(0,n) else (4 if i%2 else 2) for i in range(n+1)]
    for i in range(n+1):
        t=i*h
        tot+=w[i]*sum(w[j]*math.exp(-y*(t+j*h)+s*s*t*j*h/T) for j in range(n+1))
    return tot*h*h/9*y*y
for H in (25,50,100,200,300): print(H, "%.4g"%ratio2(H,17.,d))
print("D. payouts-only settlement: wait T/(s/yield)^2 for bias share eps and noise eta (noise over value)")
# scale free: put y=1,s=1 in units: exponent -(t+t')+tt'/tau, tau=T y^2/s^2
def rel_noise(eps,tau,n=200):
    H=math.log(1/eps);h=H/n
    w=[1 if i in(0,n) else (4 if i%2 else 2) for i in range(n+1)]
    e=[math.exp(-i*h) for i in range(n+1)]
    m2=0
    for i in range(n+1):
        m2+=w[i]*e[i]*sum(w[j]*e[j]*math.exp(i*h*j*h/tau) for j in range(n+1))
    return math.sqrt(max(m2*h*h/9-(1-eps)**2,0))
def low(eps,eta,cmax):   # rival worlds have a yield c times larger, 1<c<=cmax, value 1/c
    best=0
    for i in range(1,4000):
        c=1+i*(cmax-1)/3999
        g=(1-eps)-(1+eps)/c
        if g>0: best=max(best,math.log(1+(g/eta)**2)/(c-1)**2)
    return best
for eps in (.02,.05,.1,.2):
  for eta in (.25,.5,1.):
    a,b=1e-3,1e4
    for _ in range(45):
        m=math.sqrt(a*b)
        if rel_noise(eps,m,60)>eta:a=m
        else:b=m
    half=math.log(1+((1-3*eps)/(2*eta))**2)
    print(eps,eta,"lower(factor 2)",round(half,3),"lower(best pair, c<=2.7)",round(low(eps,eta,2.718),3),"truncated rule",round(b,3),"proved upper",round(math.log(1/eps)**2/math.log(1+eta**2),3))
print("E. payouts plus later price, mistake that stays: noise over reward")
def var(T,eG,n=400):
    q=math.exp(-d*T)
    return simpson(lambda t:s*s*math.exp(s*s*t)*(math.exp(-d*t)+q*(eG-1))**2,0,T,n)
for eG in (1.2,2,math.e,1e6):
    print(round(eG,2),[(T,round(math.sqrt(var(T,eG))/((1-math.exp(-d*T))*(eG-1)),3),"floor",round(1/math.sqrt(math.exp((d*(1-1/eG))**2*T/s**2)-1),3)) for T in (1,5,17,43)])
random.seed(20261226)
T,eG,n,N=17.,2.,170,20000
dt=T/n;q=math.exp(-d*T);S=S2=0
for _ in range(N):
    M=1.;I=0.
    for i in range(n):
        M1=M*math.exp(s*math.sqrt(dt)*random.gauss(0,1)-s*s*dt/2)
        I+=d*dt*math.exp(-d*(i+.5)*dt)*(M+M1)/2;M=M1
    y=I+q*eG*M;S+=y;S2+=y*y
m=S/N;v=S2/N-m*m
print("MC T=17 eG=2: mean",round(m,4),"formula",round(1-q+q*eG,4),"var",round(v,4),"formula",round(var(T,eG),4),"se of mean",round(math.sqrt(v/N),4))
print("F. linear market with payouts")
Sig,a,sq,k,r=1.,.5,1.,.1,.04
kap=r+a
def mk(V,sD):
    b2=(Sig-2*a*V)/V**2-(kap/sD)**2
    b=sq*math.sqrt(b2);D=Sig/V-a;rho=math.sqrt(2*k/V)-1
    return b,D,rho
def Tc(V,sD,h):
    b,D,rho=mk(V,sD);C=b/(1+rho);g=b*V/sq**2;w=math.exp(-r*h);G=1-math.exp(-(r+D)*h);rp=rho/G
    J=lambda o:g*(rp*w*(D*math.cos(o*h)+o*math.sin(o*h))-(1+rp)*D)/(D*D+o*o)
    top=max(20*D*(1+rp)/(rp*w),20/h);st=min(.02*D,.02/h)
    best=max(((J(i*st),i*st) for i in range(int(top/st)+1)))
    return 1/(2*best[0])/C, 2*(1+rho)*G*(G+rho)/(rho*w)**2, best[1], G
for sD in (.5,2.):
  for V in (.15,.10,.05,.02):
    print("sD",sD,"V",V,[(h,)+tuple(round(x,3) for x in Tc(V,sD,h)) for h in (.05,.2,1,3)])
V,sD,h=.1,.5,.1
b,D,rho=mk(V,sD);G=1-math.exp(-(r+D)*h);random.seed(7)
dt=.001;n=int(h/dt);disc=[math.exp(-r*(i+.5)*dt) for i in range(n)];w=math.exp(-r*h)
mu=p=0.;gQ=b*V/sq**2;gD=kap*V/sD**2;sd=math.sqrt(dt)
Se2=Sxy=Syy=0;cnt=0;tot=0
for _ in range(20000):   # blocks one after the other
    p0,e0=p,mu-p;A=0.
    for i in range(n):
        e=mu-p
        dQ=b*e*dt+sq*sd*random.gauss(0,1); dDv=kap*mu*dt+sD*sd*random.gauss(0,1)
        A+=disc[i]*dDv
        mu1=mu-a*mu*dt+math.sqrt(Sig)*sd*random.gauss(0,1)
        p=p-a*p*dt+gQ*dQ+gD*(dDv-kap*p*dt);mu=mu1
        tot+=e*e;cnt+=1
    y=A+w*p;Se2+=e0*e0;Sxy+=e0*(y-p0);Syy+=(y-p0)**2
print("sim V",round(tot/cnt,4),"target",V,"slope of (y-p) on gap",round(Sxy/Se2,4),"se",round(math.sqrt((Syy/Se2-(Sxy/Se2)**2)/20000),4),"formula G",round(G,4))
# direct wave: gain per u^2
h=.2;b,D,rho=mk(.05,.5);g=b*.05;w=math.exp(-r*h);G=1-math.exp(-(r+D)*h);rp=rho/G
o=Tc(.05,.5,h)[2];dt=2e-4;L=200.;n=int(L/dt);nh=int(round(h/dt));qv=[0.]*(n+nh+1)
u=[math.cos(o*i*dt) for i in range(n)]
for i in range(n+nh): qv[i+1]=qv[i]+dt*(-D*qv[i]+(g*u[i] if i<n else 0))
gain=sum(u[i]*(-(qv[i]+qv[i+1])/2+rp*(w*(qv[i+nh]+(qv[i+nh+1] if i+nh+1<len(qv) else 0))/2-(qv[i]+qv[i+1])/2)) for i in range(n))/sum(x*x for x in u)
J=g*(rp*w*(D*math.cos(o*h)+o*math.sin(o*h))-(1+rp)*D)/(D*D+o*o)
print("wave V=.05 h=.2: gain",round(gain,5),"J",round(J,5))

print("G. wait h (years, r=.04) after which no group below n times the market can gain by pushing, from the proved bound with G=1-w")
for rho in (.414,1.,2.162,3.472):
    row=[]
    for nn in (1,3,10):
        lo,hi=0.,1.
        for _ in range(60):
            w=(lo+hi)/2
            if 2*(1+rho)*(1-w)*(1-w+rho)>=nn*(rho*w)**2: lo=w
            else: hi=w
        row.append((nn,round(-math.log(lo)/.04,1)))
    print(rho,row)
