"""Constants of the sections on the watched agent (ob) and on the cube-root law (cr). Interval arithmetic (mpmath.iv), then checks by random search."""
import numpy as np
from mpmath import iv, mp, mpf
iv.dps=30; I=iv.mpf; E=iv.exp; Lg=iv.log; S=iv.sqrt; fails=0
def check(n,ok):
    global fails; fails+=not ok; print(('ok   ' if ok else 'FAIL ')+n)
up=lambda v:mpf(v.b.b if hasattr(v.b,'b') else v.b); lo=lambda v:mpf(v.a.a if hasattr(v.a,'a') else v.a)
beta=lambda th:Lg(1+S(iv.pi/th))
def C(L,g,c,w,th,a0,l0):                # sharper rate constant, units h=1, g=k/h^2, l=L+l0, s^2=c^2/(2(L+a0))
    L,g,c,w,th,a0,l0=map(I,(L,g,c,w,th,a0,l0)); z=(1-w)/2-c; s2=c*c/(2*(L+a0)); b=L+l0+beta(th)
    return g*E(s2/(4*g))/(S(s2)*L)*((1+2*S(s2*E(-a0)/g))**2*(S(b/2)/z+z/S(2*b)*4*th*(1+c/z)**2/w**2)+z/S(2*b)*E(-l0)/(g*E(I(1))))
for n,g,L,K in(('general',2,'5.5',56),('centred','0.5','4.2',18)):
    r=min((up(C(L,g,c,w,th,a0,l0)),c,w,th,a0,l0) for c in('0.24','0.25') for w in('0.03',) for th in('0.0002','0.0003') for a0 in('0','1','1.5','2') for l0 in('-1','0','1'))
    check(f'sharper rate, {n}: C({L}) <= {mp.nstr(r[0],6)} <= {K} at (c,w,theta,a0,l0)={r[1:]}',r[0]<=K)
    u=1/(E(I(L))-E(I(1))); check(f'   uL = {mp.nstr(lo(u*I(L)),5)} > 1/{K}',lo(u*I(L))>mpf(1)/K)
print('limits L->inf: 32 and 8')
def R(V,c,w,s,th,l,second=False):       # Pi/c0 bound at error V (units of h^2)
    V,c,w,s,th,l=map(I,(V,c,w,s,th,l)); z=(1-w)/2-c; b=l+beta(th)
    W=V+s*s if second else (S(V)+2*s*E(-c*c/(4*s*s)))**2
    return E(s*s/2)/s*(W*S(b/2)/z+z/S(2*b)*(W*4*th*(1+c/z)**2/w**2+E(-l-1)))
from scipy.optimize import minimize
def fit(V,second):
    def f(x):
        c=0 if second else .5/(1+np.exp(-x[0])); w,s,th,l=np.exp(x[1:]); z=(1-w)/2-c
        if z<=0: return 1e9
        b=l+np.log(1+np.sqrt(np.pi/th)); W=V+s*s if second else (np.sqrt(V)+2*s*np.exp(-c*c/(4*s*s)))**2
        return np.exp(s*s/2)/s*(W*np.sqrt(b/2)/z+z/np.sqrt(2*b)*(W*4*th*(1+c/z)**2/w**2+np.exp(-l-1)))
    r=min((minimize(f,x,method='Nelder-Mead',options=dict(maxiter=5000,maxfev=5000,xatol=1e-7,fatol=1e-11)) for x in([0,-3.4,-2.7,-8.3,1.],[0,-3,-3.5,-7,1.5])),key=lambda r:r.fun).x
    return ['0' if second else '%.5g'%(.5/(1+np.exp(-r[0])))]+['%.5g'%q for q in np.exp(r[1:])]
Vs={}
for sec,V in((False,'0.00258'),(True,'0.0015')):
    while True:
        p=fit(float(V),sec); r=R(V,*p,second=sec)
        if up(r)<mpf('0.399'): break
        V='%.3g'%(float(V)*.98)
    Vs[sec]=I(V); check(f"{'variance only' if sec else 'sub-Gaussian'}: R(V*={V}) <= {mp.nstr(up(r),6)} < 0.399 at (c,w,s,theta,l)={p}",True)
    k1,k2=Vs[sec]*I('0.18'),Vs[sec]*I('0.72'); print(f'   frontier V >= kappa k/(1-w)^2: kappa general {mp.nstr(lo(k1),5)}, centred {mp.nstr(lo(k2),5)}')
q=(iv.pi/4)**(I(2)/3)/I('2.25'); k1,k2=Vs[False]*I('0.18'),Vs[False]*I('0.72')
print(f'cube-root law: lower {mp.nstr(lo(k1*q),5)}, centred {mp.nstr(lo(k2*q),5)}; upper 3(4/pi)^(1/3) = {mp.nstr(up(3*(4/iv.pi)**(I(1)/3)),7)}')
um=(4/(iv.pi*20))**(I(1)/3); ex=I("0.063277")/2*S(1+I("0.063277")**2/4)*um/20
lw,uw=lo(k1*q*(I("1.5")/I("1.625"))**2),up(I("3.25")*(4/iv.pi)**(I(1)/3))
check(f'approximate equilibria, k<=V0/20: u<= {mp.nstr(up(um),6)} < 0.4; A at u=0.4 {mp.nstr(up(1-I("0.6")**I("1.5")+I("0.05")),6)} < 0.6; band {mp.nstr(lw,5)} >= 1.4e-4, {mp.nstr(uw,6)} <= 3.6; extra term {mp.nstr(up(ex),4)} < 0.001',up(um)<.4 and up(1-I('0.6')**I('1.5')+I('0.05'))<mpf('0.6') and lw>=mpf('1.4e-4') and uw<=mpf('3.6') and up(ex)<mpf('0.001'))
um=(4/(iv.pi*15))**(I(1)/3); check(f'k<=V0/15: u<= {mp.nstr(up(um),6)} < 0.44; share {mp.nstr(lo((1-um)**I("1.5")),6)} > 0.4',up(um)<.44 and lo((1-um)**I('1.5'))>mpf('0.4'))
check('second entry of the frontier is larger',up(k1*q*(I(1)/15)**(I(1)/3))<lo(Vs[False]/4))
# joint estimate: q + z^2 E f(X) <= E X^2 for laws of X given public information (z=1), and pointwise with the multiplier
x=np.linspace(-14,14,5601); worst=-9.
for m in np.linspace(0,10,2001):
    f=np.maximum(abs(x-m)-2,0)**2+np.maximum(2*abs(x)-1,0)-x*x+2*max(m-1,0)*(x-m); worst=max(worst,f.max())
check(f'joint estimate, pointwise on a grid: largest excess {worst:.2e}',worst<1e-9)
# linear rule, a=0: f(w) <= (4/pi)/(1-w)^2 ; two-state example
v,h=1e-5,.05
for v in(1e-5,1e-6):
    l=np.log(h*h/v); b=l+np.log(2); print(f'bookmaker, charge 0.1, V={v:g}: gain/c0 <= {np.exp(2*v)*np.sqrt(v)/h*(np.sqrt(8*b)+1/(2*np.e*np.sqrt(2*b))):.4f}')
print('failures:',fails)
raise SystemExit(1 if fails else 0)
