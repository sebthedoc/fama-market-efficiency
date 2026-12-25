"""Numbers of work 5. Each block names the place in the text."""
import numpy as np, itertools
from math import sqrt,log,exp,pi
rng=np.random.default_rng(5)
from statistics import NormalDist
nd=NormalDist()
print("## ledger example: value 110/90, one informed unit, one noise unit, price = best estimate; then price 4 too high")
for add in (0,4):
    inf=noi=set_=seller=0
    for v,z in itertools.product((110,90),(1,-1)):
        x=1 if v>100 else -1; q=x+z
        pub={2:110,0:100,-2:90}[q]; p=pub+add
        inf+=x*(v-p)/4; noi+=z*(v-p)/4; set_+=-(q)*(v-p)/4
    print(add,"informed",inf,"noise",noi,"setter",set_, "extra seller of one unit gains",add)
print("## contract, S=1000, M0=.25")
for M1 in (.0,.09,.0908,.16,.21): print(M1, "root bound",1000*sqrt(.25-M1),"fixed-noise",1000*nd.pdf(nd.inv_cdf(.5)))
for p0 in (.5,.2,.1,.05): print("p0",p0,"phi",round(nd.pdf(nd.inv_cdf(p0)),4),"sqrt",round(sqrt(p0*(1-p0)),4))
print("## two values +-1, one switch a year on average (rate 1 each way), noise 1; rule x=beta g; exact integrals")
def two(r,nu=1.0,n=400001):
    # density of p ~ exp(-2nu/(r(1-p^2)))/(1-p^2)^2 ; p=tanh(u)
    u=np.linspace(-14,14,n); c2=np.cosh(u)**2
    lw=-2*nu/r*c2+np.log(c2)      # (1-p^2)^-2 dp = cosh^4 * sech^2 du
    lw-=lw.max(); w=np.exp(lw); return float((w/c2).sum()/w.sum())
print(" beta^2   error V   root V   gain beta*V   asymptotic sqrt(2 V ln 1/V)   drifting value same V0 and same reversion: sqrt(Sigma-2aV), a=2, Sigma=4")
rows=[]
for r in (1,4,16,64,256,1024,4096,16384,65536):
    V=two(r); rows.append((V,sqrt(r)*V)); print(r,round(V,5),round(sqrt(V),4),round(sqrt(r)*V,4),round(sqrt(2*V*log(1/V)),4),round(sqrt(4-4*V),4))
# simulation check of V at r=16
dt=2e-4;N=20000;T=30000; p=np.zeros(N);g=np.where(rng.random(N)<.5,1.,-1.);s=0;c=0;r=16.;gain=0
for k in range(T):
    g=np.where(rng.random(N)<dt,-g,g); 
    dQ=sqrt(r)*g*dt+sqrt(dt)*rng.standard_normal(N)
    if k>T//5: s+=((g-p)**2).mean(); c+=1
    p=np.clip(p-2*p*dt+sqrt(r)*(1-p*p)*(dQ-sqrt(r)*p*dt),-1+1e-12,1-1e-12)
print("simulated V at r=16:",s/c)
g=np.exp(np.linspace(log(.35),log(3e5),60))
with open('two.dat','w') as f:
    f.write('V gain drift\n')
    for r in g:
        V=two(r); f.write(f"{V:.6g} {sqrt(r)*V:.6g} {sqrt(4-4*V):.6g}\n")
print("## rare news: ceiling from the variance alone, and the bound; units sigma=1,a=1,V0=1 (in units of sqrt(2 a V0))")
for rho in (1,.1,.01,.001,1e-4): print(rho, round(2*sqrt(rho*log(1+1/rho))/sqrt(2),4))
print("## charge |x|: cost of a seen order; X=+3 or -1 against centred")
print("## one fact, exponential end: shares")
print("## push: 35 per cent, 1.5 years:",.35*sqrt(1.5),"; half-life one year -> mean life",1/log(2),.35*sqrt(1/log(2)))
print("## floor from net earnings: root 2(k+n)")
for k in (.0001,.0005,.002): print(k,sqrt(2*k))
print("## cost table: gap needed c*t; twin ratio years",(2/.28)**2, 8.6/30.7, .28*sqrt(40))
print("## Brier",sqrt(.0771))
print("## movement example two states, V: 2a(V0-V) with a=1,V=.625 ->",2*(1-.625))
print("## fund discount f/(f+g):", .01/(.01+.03))

print("## section 12: floor from the published shares left; simple rule; section 11: swings of the value")
c=[1,.78,.58,.46,.16,.08,.09,.04,.02,.02,.01]
print(sum(x*x for x in c),1.95*sum(x*x for x in c)**.5)
import math
for hl in (1,): print("mean life",hl/math.log(2),"error",.35*(hl/math.log(2))**.5)
print("one day",.35*(1/252)**.5)
for v in (.232,.294): print("value swing",v,"error",((v*v-.207**2)/(2*.24))**.5)
