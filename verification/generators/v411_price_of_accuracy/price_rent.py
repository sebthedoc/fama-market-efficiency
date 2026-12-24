import numpy as np
rng=np.random.default_rng(2);bad=0
for _ in range(400):
    a,S=np.exp(rng.normal(0,.5,2));V0=S/2/a;k=V0/2*rng.uniform(.01,.9);V=2*k+(V0-2*k)*rng.uniform(.02,.98)
    c=np.sqrt(S-2*a*V);eta=(np.sqrt(2*k)*S/(2*V**1.5)-a)/c;n=(S+c*c)/2/c;q=np.sqrt(2*k);val=c*(1-q/np.sqrt(V))-eta*V
    rho=np.sqrt(V0)*np.linspace(.005,6,4000)[:,None];r=np.r_[0,np.logspace(-3,2,30)]*c if eta<=0 else np.array([0.])
    m=n-a*rho**2/c-r;G=m-q*abs(m)/rho-eta*rho**2
    bad=max(bad,(G.max()-val)/(1+abs(val)))
print('contract with rent: largest excess of a deviation over the rule (relative)',bad)
