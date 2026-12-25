# Checks the formulas as printed in appendix C (closed form against the equation, and against the Poisson formula) and the numbers of A, C and D.
from math import *
def sol(kap,m):                       # a=1, V0=1
    lo,hi=1,1+4*kap**(2/3)+4*kap**2
    for _ in range(200):
        y=(lo+hi)/2; lo,hi=(y,hi) if (y-1)*(y+1)**2/4<kap*kap else (lo,y)
    nu=1-1/m; v=(3*y+1)/(y+1)**2; ga=sqrt(nu)/(m*kap)
    V=1-(sqrt(ga*ga+1-nu*v)-ga)**2
    return y,v,V,V-nu*v
def forrent(x,m):
    lo,hi=1e-6,1e9                    # rent falls in kappa
    for _ in range(200):
        k=sqrt(lo*hi); lo,hi=(k,hi) if sol(k,m)[3]>x else (lo,k)
    return sol(lo,m)[2]
def table():
    xs=[.1,.02,.002,2e-4,2e-5]; out=['$2k/V_0$ & $0.1$ & $0.02$ & $0.002$ & $2\\cdot10^{-4}$ & $2\\cdot10^{-5}$ \\\\ \\midrule','$m=1$ (all know the value) & 1 & 1 & 1 & 1 & 1 \\\\']
    for m in (2,3,5,10,100):
        out.append(f'$m={m}$ & '+' & '.join('no trade' if x>=1/m else f'{forrent(x,m)/x:.3g}' for x in xs)+' \\\\')
    return '\n'.join(out)+' \\bottomrule'
if __name__=='__main__':
    print(table())
    import cmath
    for kap in (.5,5,300):
        y,v,V,x=sol(kap,2); eta=(3*y+1)/(2*sqrt(y)); g=sqrt(y)*(y-1)/2; e0=sqrt(y); worst=0
        def E(w,start):                # root of the cubic on the axis, followed from s=0 by Newton
            s=start
            for _ in range(60):
                f=s**3-eta*s*s+(1+w*w)*(s+g); s-=f/(3*s*s-2*eta*s+1+w*w)
            return s
        Es=[];s=e0+1e-3j*e0;W=[];wt=[]; h=2e-3; u=-12+h/2       # w=exp(u), midpoint rule with the Poisson weight
        while u<25:
            w=exp(u); s=E(w,s*(1+1e-9j)); Es.append(s);W.append(w);wt.append(h*w/(1+w*w)*2/pi); u+=h
        worst=max(abs(abs(s)**2/(1+w*w+kap**2*abs(s/(s+g))**2)-1) for s,w in zip(Es,W))
        mean=lambda f:sum(f(i)*wt[i] for i in range(len(W)))
        psi=[kap**2*abs(s/(s+g))**2/(1+w*w) for s,w in zip(Es,W)]
        Vp=1-exp(-mean(lambda i:log(1+.5/psi[i]))); Vi=.5*(1-exp(-mean(lambda i:log(1+1/psi[i]))))
        print(f'kappa {kap}: error of the equation on the axis {worst:.1e}; V closed {V:.5f}, by Poisson {Vp:.5f}; 2k closed {x:.5f}, by Poisson {Vp-Vi:.5f}')
    print('example: exact, leading term',[(m,round(30*sqrt(forrent(1/900,m)),2),round(sqrt(1.19055*((m-1))**(2/3)*900**(1/3)),2)) for m in (2,10)])
    V=10.
    for _ in range(500): V=.5*V+.5*10*max(0,1-10*V/900)/(1-V/900)
    print('floor ten parts',round(sqrt(V),3)); print('C*',3/2**(4/3), (27/4)**(1/3)/2**(2/3))
    ph=lambda z:exp(-z*z/2)/sqrt(2*pi); Q=lambda z:erfc(z/sqrt(2))/2; ps=lambda z:ph(z)-z*Q(z)
    print('gap shares',[round(ps(z)/ps(0),3) for z in (.5,1,2)])
    q=1e-4; G=lambda r:(1-q)*sqrt((1-r)/2)*sqrt(2/pi)+q*sqrt(r/q); print('rare shock',round(G(0),4),round(G(.5),4))
    for th in (.97,.99,.995,.998):
        v=16.; sr=1+2*(1-th)*v; kl=600*(v/sr)**2*(1-th)**3/(1+th); print('KL bound',th,round(kl,5),'months',round(log(.5)/log(th)),'condition',2*(1-th)*v<=1)
    print('G',sqrt(2*16/pi))
    for n,r in ((500,.147),(1000,.21),(1500,.272),(2000,.326),(2500,.365),(5000,.496)): print(n,round(1e4*r/(n*(1-r)+r),2),end='; ')
    print(); print('corrections',2.33/.29,2.33/.29*2.81, [round(1/x) for x in (2.33e-4,8.04e-4,2.25e-3)], 'lognormal',(8779/5239)**2)
