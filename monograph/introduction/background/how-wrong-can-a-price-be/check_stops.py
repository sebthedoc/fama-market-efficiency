"""Numbers and checks for Appendix F (when correction stops). Runs in seconds."""
import numpy as np
from math import sqrt
def bis(f,a,b,n=200):
    fa=f(a)
    for _ in range(n):
        m=(a+b)/2
        if (f(m)>0)==(fa>0): a=m
        else: b=m
    return (a+b)/2
print("A. risk, value paid to holders: R(r), V/D; earlier solver gives .9995 .987 .951 .846 .672 .441")
R=lambda r: sqrt((1-r)/(1+r))/r*(2+r+sqrt(2-r*r))
for x in (.05,.27,.54,1.08,2,4):
    r=bis(lambda r:R(r)-x,1e-9,1-1e-12); V=(1-r)/r
    print(f"  R={x}: V/D={V/(x*x/8):.4f}")
print("B. quadratic equations, residuals at random r")
rng=np.random.default_rng(1)
for r in rng.uniform(0,1,4):
    u=(1-r-r*r+sqrt(2-r*r))/(1-r*r); a=(1+r+u*(1-r))**2-2*u*r-2*u*u*(1-r)
    w=1/(1+r); b=(1+w*(1-r))**2-2*w-2*w*w*(1-r); print(f"  {a:.1e} {b:.1e}")
print("C. simulated income (Riccati position, integrates the equation of the proof along simulated paths; checks the algebra after that equation), nu=S=g=1, r=.6")
# finite horizon: solve q backward, then CE(H)=c(H); compare the rate with r(1-r)/(1+r)
def ce(r,h,extra,H,dt=1e-3):   # gain per unit held = dp + extra*e dt ; S=g=1
    q=0.;c=0.
    for _ in range(int(H/dt)):
        c+=q*(1-r)*dt; q+=dt*((h+extra+q*(1-r))**2-2*q*h-2*q*q*(1-r))
    return c/H,q
r=.6; print("  never shown:",ce(r,r,0,400)[0],r*(1-r)/(1+r))
print("  paid to holders:",ce(r,r,1,400)[0],(1-r-r*r+sqrt(2-r*r))/(1+r))
print("  silence with truth d=.1:",ce(0,.1,0,2000,5e-3)[0],.1)
# direct simulation of the market: check V, var rate of p and drift share
dt=2e-3;n=4000;T=30;r=.6;b=r/sqrt(1-r*r);e=np.zeros(n);w=np.zeros(n);s2=0
rg=np.random.default_rng(2);k=int(T/dt);acc=0;m=0;pp=0
pos=2*r/(1+r)
for i in range(k):
    dW=rg.standard_normal(n)*sqrt(dt);dB=rg.standard_normal(n)*sqrt(dt)
    dp=r*(e*dt+dW+dB/b); w+=pos*e*dp; e=e+dW-dp
    if i>k//3: acc+=np.mean(e*e);m+=1;pp+=np.mean(dp*dp)/dt
print(f"  market simulated: V={acc/m:.4f} (formula {(1-r)/r:.4f}); variance rate of price {pp/m:.4f} (1); mean gain per year {w.mean()/T:.4f} (n*r*V={pos*r*(1-r)/r:.4f})")
print("D. border: 3-2sqrt2 =",3-2*sqrt(2),"; V there / (S/nu) =",sqrt(2),"; (sqrt2-1)/2 =",(sqrt(2)-1)/2)
g=np.linspace(0,1,200001); print("  max r(1-r)/(1+r):",(g*(1-g)/(1+g)).max(),"  max (1-r2)/(5-2r+r2):",((1-g*g)/(5-2*g+g*g)).max())
for x in (.05,.1,.15):
    lo=bis(lambda r:r*(1-r)/(1+r)-x,1e-12,sqrt(2)-1);hi=bis(lambda r:r*(1-r)/(1+r)-x,sqrt(2)-1,1-1e-12)
    print(f"  gf/nu={x}: small error {(1-hi)/hi:.3f}, tipping point {(1-lo)/lo:.2f} (S/nu); capacity share to lose {1-sqrt((1+lo)*(1-hi)/((1-lo)*(1+hi))):.2f}")
print("E. payers who leave, linear demand, units Sigma=V0=1 (a=1/2), sigma0=1")
for L in (.5,.8,.95):
    VL=1-L*L; rc=(1-sqrt(1-L*L))/L; Vc=1-rc*rc
    f=lambda r,L=L:r*(1-r/L)/(1-r*r); G=np.linspace(0,L,400001)[:-1]
    print(f"  L={L}: V_L={VL:.3f} closes at capacity {f(rc):.4f} (grid {f(G).max():.4f}), last volume {(1-rc*rc)/2:.3f}, V_c={Vc:.3f} formula {2*sqrt(VL)/(1+sqrt(VL)):.3f}")
P=lambda k,L=.8:(lambda V:sqrt(1-V)*max(0,1-sqrt(1-V)/L)*(1-sqrt(2*k/V)))((2*k)**(1/3))
ks=[k for k in np.linspace(.2,.02,180001) if P(k)<.02 and k<.1]
k0=ks[0];V=(2*k0)**(1/3);print(f"  lone corrector, L=.8, fee .02: leaves at k={k0:.4f}, error {V:.3f}, volume {1-sqrt(1-V)/.8:.3f}")
for L in (.8,.6):
    for k in (.001,.01): print(f"  L={L}, k={k}: 2k={2*k}, V_L={1-L*L:.2f}, V_P={2*k/(L*L+2*k):.4f}, V_R={bis(lambda V:sqrt(1-V)*(.5+k/V)-L,2*k,1-L*L):.4f}")
