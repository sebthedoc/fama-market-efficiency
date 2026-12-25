"""Ample total wealth. Mistake f fades at nu and ends at a stroke at rate la. Correctors: risk aversion g, bill chi while in.
y=1+theta*e (wealth after the stroke over before). B(y)=(1-y^(1-g))/(g-1)-(y-1)y^-g (g=1: ln y-1+1/y).
In and indifferent: g th^2 w^2/2=chi-la B(y), e=(y-1)/th, expected fall while open m=g th w^2-la e y^-g."""
import numpy as np
from scipy.optimize import brentq
def loss(y,g): return np.log(y) if g==1 else (1-y**(1-g))/(g-1)
def B(y,g): return loss(y,g)-(y-1)*y**-g
def N(y,g): return loss(y,g)-.5*(y-1)*y**-g
def solve(e,w,g,chi,la):
    """theta, m at gap e"""
    th0=np.sqrt(2*chi/g)/w
    F=lambda th: .5*g*th*th*w*w-chi+la*B(1+th*e,g)
    th=brentq(F,0,th0*(1+1e-12),xtol=1e-15) if la>0 and e>0 else th0
    return th,g*th*w*w-la*e*(1+th*e)**-g
def direct(e,w,g,chi,la):
    """same m found without the first-order formulas: smallest m with max_theta G >= chi"""
    from scipy.optimize import minimize_scalar
    def best(m):
        r=minimize_scalar(lambda t:-(t*m-.5*g*t*t*w*w+la*loss(1+t*e,g)),bounds=(0,60*np.sqrt(2*chi/g)/w),method='bounded',options=dict(xatol=1e-12));return -r.fun-chi
    return brentq(best,-.5,1,xtol=1e-12)
def ebar(w,g,chi,la):
    if g>1 and chi>=la/(g-1): return np.inf
    Y=brentq(lambda ly:N(np.exp(ly),g)-chi/la,1e-12,40);y=np.exp(Y)
    th=np.sqrt(la*(y-1)*y**-g/g)/w
    return (y-1)/th
def edge(w,g,chi,la,nu):
    hi=np.sqrt(2*g*chi)*w/nu if nu else None
    return brentq(lambda e:solve(e,w,g,chi,la)[1]-nu*e,1e-12,hi)
def gapof(fs,w,g,chi,la,nu):
    from scipy.integrate import solve_ivp
    f0=edge(w,g,chi,la,nu)
    s=solve_ivp(lambda T,e:[solve(e[0],w,g,chi,la)[1]/nu],[0,np.log(max(fs)/f0)],[f0],rtol=1e-9,atol=1e-12,dense_output=True)
    return [f if f<=f0 else s.sol(np.log(f/f0))[0] for f in fs]
if __name__=='__main__':
    print('A. check of m: formula against direct search')
    for a in [(.2,.25,3,.02,.5),(.2,.25,3,.02,.03),(1.,.25,3,.02,.03),(.1,.05,3,.02,.2),(.3,.25,1,.02,.5),(.3,.25,.5,.02,.5)]:
        print(a,'m %.8f direct %.8f'%(solve(*a)[1],direct(*a)))
    print('B. w=.25,g=3,chi=.02,nu=.2: h=%.4f h/nu=%.3f'%(.25*np.sqrt(.12),.25*np.sqrt(.12)/.2))
    fs=[.1,.2,.4,.8,1.6,5,50]
    for la in (0,.03,.05,.1,.25,.5,1,2):
        w,g,chi,nu=.25,3,.02,.2;f0=edge(w,g,chi,la,nu) if la else w*np.sqrt(2*g*chi)/nu
        E=gapof(fs,w,g,chi,la,nu); eb=ebar(w,g,chi,la) if la else np.inf
        ms=[solve(e,w,g,chi,la) for e in E]
        print('la',la,'edge %.3f largest gap %.3f h/la %.3f'%(f0,eb,w*np.sqrt(2*g*chi)/la if la else np.inf))
        print('   gap',[round(float(e),3) for e in E],'\n   fall while open',[round(float(m[1]),4) if f>f0 else round(nu*f,4) for m,f in zip(ms,fs)],'\n   total fall',[round(float(m[1]+la*e),4) if f>f0 else round((nu+la)*f,4) for m,e,f in zip(ms,E,fs)],'\n   position/its value at small gaps',[round(float(m[0]*w/np.sqrt(2*chi/g)),3) if f>f0 else 0 for m,f in zip(ms,fs)])
    print('C. greatest total expected fall over all la with m>=0, in units of h, as function of z=gap*sqrt(chi)/w')
    for g in (.5,1,2,3,5,10):
        z=lambda ly:np.sqrt(g*(np.exp(ly)-1)*np.exp(g*ly)*N(np.exp(ly),g))
        row=[]
        for t in (.02,.05,.1,.2,.4,1,2,5):
            ly=brentq(lambda s:z(s)-t,1e-9,30);y=np.exp(ly);row.append((round(float(np.sqrt((y-1)*y**g/(2*N(y,g)))),3)))
        print(' g',g,dict(zip((.02,.05,.1,.2,.4,1,2,5),row)))
    print('   the same over kappa*sigma_total, sigma_total^2=w^2+la e^2')
    for g in (1,3,5):
        row=[]
        for t in (.02,.05,.1,.2,.4,1,2,5):
            zz=lambda ly:np.sqrt(g*(np.exp(ly)-1)*np.exp(g*ly)*N(np.exp(ly),g))
            ly=brentq(lambda s:zz(s)-t,1e-9,30);y=np.exp(ly);M=np.sqrt((y-1)*y**g/(2*N(y,g)))
            # chi=1,w=1: la=1/N, e=t
            row.append(round(float(M/np.sqrt(1+t*t/N(y,g))),3))
        print(' g',g,row)
    print('D. gaps against the limit, chi=.02, g=3: gap, w, h, largest total fall, shortest expected life g/h and with the new limit')
    for e,w in ((.3,.25),(.2,.1),(.1,.05),(.3,.05),(1.,.25)):
        g,chi=3,.02;h=w*np.sqrt(2*g*chi)
        la=brentq(lambda la:ebar(w,g,chi,la)-e,(g-1)*chi*1.0000001,500);print(e,w,'h %.4f'%h,'M %.4f'%(la*e),'ratio %.3f'%(la*e/h),'life %.2f -> %.2f'%(e/h,1/la))
    print('E. skewness of one-day gains (252 days) and one-year book risk ratio at the largest gap')
    for w,la in ((.25,.5),(.25,.1),(.05,.5),(.05,.2)):
        e=ebar(w,3,.02,la);v=(w*w+la*e*e)/252;print('w',w,'la',la,'largest gap %.3f'%e,'daily skew there %.2f, at half of it %.2f'%(la*e**3/252/v**1.5,la*(e/2)**3/252/((w*w+la*e*e/4)/252)**1.5),'position ratio %.3f'%(solve(e,w,3,.02,la)[0]/(np.sqrt(.04/3)/w)))
    print('F. total fall against sqrt(2 g chi (w^2+la e^2)): largest ratio over 20000 random cases (g .2-12, la 0-5, e 0-3, chi .001-.2, w .02-.5)')
    r=np.random.default_rng(1);worst=0;lowest=9
    for _ in range(20000):
        g,la,e,chi,w=r.uniform(.2,12),5*r.random()**3,3*r.random()**2,.001*200**r.random(),.02*25**r.random()
        M=solve(e,w,g,chi,la)[1]+la*e;worst=max(worst,M/np.sqrt(2*g*chi*(w*w+la*e*e)));lowest=min(lowest,M/np.sqrt(2*g*chi)/w)
    print('  largest %.6f; smallest total fall over h %.6f'%(worst,lowest))
