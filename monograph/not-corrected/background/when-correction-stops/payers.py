"""Numbers of Sections 2 to 6 and 9 of 'When correction stops'. Runs in seconds. Output: payers.out"""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.integrate import quad
def p(*a): print(*[f'{x:.4g}' if isinstance(x,(float,np.floating)) else x for x in a])
pct=lambda v:30*np.sqrt(v)          # size of the error in per cent if V0 is 30 per cent squared
def argmax(f,lo,hi):
    x=np.linspace(lo,hi,20001)[1:-1]; i=int(np.argmax([f(t) for t in x])); d=x[1]-x[0]
    return minimize_scalar(lambda t:-f(t),bounds=(max(lo,x[i]-d),min(hi,x[i]+d)),method='bounded',options=dict(xatol=1e-13)).x
p('== s2: loss per share, per cent of the price; Sigma=900 per year, a=1/2, orders gathered over a day of 1/250 year')
for v in (1,.75,.36,.04,0): p('error (per cent)',pct(v),'loss per share',30*np.sqrt(1-v)*np.sqrt(np.pi/2/250))
p('one standard deviation of a day of news',30/np.sqrt(250),'factor',np.sqrt(np.pi/2))
p('== s2: loss per unit of volume at the error 2k, value of variance 1 (three kinds of news)')
def two(s):   # value +1 or -1, correlation exp(-t); density of the forecast m=tanh(u): (1-m^2)^-2 exp(-1/(s^2(1-m^2)))
    e=lambda u,j:np.exp(-np.sinh(u)**2/s**2)*np.cosh(u)**(2-2*j)   # dm=(1-m^2)du, 1/(1-m^2)=cosh(u)^2
    U=np.arcsinh(s*30**.5); f=lambda j:quad(lambda u:e(u,j)/np.cosh(U)**2,0,U,limit=800)[0]
    return f(1)/f(0)
gau=lambda s:(np.sqrt(1+2*s*s)-1)/s**2                       # d mu=-mu dt+sqrt2 dW: V^2 s^2+2V-2=0
def smo(s,b): # spectrum 4b^3/(b^2+w^2)^2, variance 1; Yovits and Jackson 1955
    return quad(lambda w:np.log1p(s*s*4*b**3/(b*b+w*w)**2),0,np.inf,limit=800)[0]/np.pi/s**2
def smo2(s,b): # check by the Riccati equation
    from scipy.linalg import solve_continuous_are as c
    A=np.array([[0,1],[-b*b,-2*b]]); Q=np.diag([0,4*b**3]); C=np.array([[s,0.]]); return c(A.T,C.T,Q,np.eye(1))[0,0]
for k in (.1,.01,.001):
    r=[]
    for f in (gau,two,lambda s:smo(s,2.),lambda s:smo(s,1.)):
        s=np.exp(brentq(lambda l:f(np.exp(l))-2*k,-3,12)); r.append(s*2*k)
    p('k',k,'diffusing',r[0],'two states',r[1],'smooth b=2',r[2],'smooth b=1',r[3])
p('check smooth',smo(5.,1.),smo2(5.,1.))
p('== s3: linear demand, L in units of sqrt(Sigma); capacity in units of D(0) sqrt(Sigma)/V0')
L=.8; Phi=lambda z,L=L:z*max(1-z/L,0)/(1-z*z)
zc=argmax(Phi,0,L); Tc=Phi(zc); p('L',L,'z_c',zc,'formula',(1-np.sqrt(1-L*L))/L,'capacity',Tc,'volume',1-zc/L,'error',1-zc**2,'per cent',pct(1-zc**2),'V_L',1-L*L,pct(1-L*L))
for t in (.05,.1,.15,.2,.24,.25):
    z=brentq(lambda z:Phi(z)-t,1e-9,zc) if t<Tc-1e-9 else zc
    p('capacity',t,'error per cent',pct(1-z*z),'volume',1-z/L,'loss/sqrtSigma',z)
z=.5; p('no reaction: error at the capacity 0.25',pct(brentq(lambda v:np.sqrt(1-v)-.25*v,0,1)))
p('independent payers: least w sqrt(N)/(q l)',3*np.sqrt(3)/2)
p('== s4: V0=1')
VL=1-L*L; Vc=2*np.sqrt(VL)/(1+np.sqrt(VL)); p('V_c',Vc,pct(Vc),'geometric mean',np.sqrt(VL),pct(np.sqrt(VL)))
for q in (.81,.64,.49,(18.2/30)**2,.36): p('2k',q,'per cent',pct(q),'loss',np.sqrt(1-q),'volume',max(1-np.sqrt(1-q)/L,0))
p('== s5: last corrector, Sigma=V0=D(0)=1, L=.8, chi=.02')
s=lambda V:np.sqrt(1-V); D=lambda l,L=L:max(1-l/L,0); w=lambda V,k:s(V)*(1-np.sqrt(2*k/V)); V1=lambda k:(2*k)**(1/3)
P=lambda k:w(V1(k),k)*D(s(V1(k))); kb=brentq(lambda k:P(k)-.02,.03,.06)
grid=np.linspace(1e-4,.4999,4000); p('P>=chi on k from',[f'{a:.4f}' for a,b in zip(grid,grid[1:]) if (P(a)-.02)*(P(b)-.02)<0])
p('border k',kb,'2k',2*kb,'error',V1(kb),pct(V1(kb)),'volume',D(s(V1(kb))),'income',P(kb),'income at D(0)',w(V1(kb),kb))
def VD(k): v=argmax(lambda V:w(V,k)*D(s(V)),2*k,1); return v,w(v,k)*D(s(v)),D(s(v))
for k in (kb,.03,.01,.001):
    sig=.02/w(V1(k),k); pr=(1-sig)*L/s(V1(k)) if k<kb else 1.
    p('k',k,'V1',V1(k),'chance',pr,'mean error',pr*V1(k)+1-pr,'foreseeing: error, income, volume',*VD(k))
p('== s5: capacity at which N correctors close, linear demand')
gN=lambda z,N:1-z*z/(N*(1+z*z)-z*z) if N else 1.
for LL in (.95,.8,.5):
    for N in (1,2,3,10,0):
        f=lambda z:Phi(z,LL)/gN(z,N); z=argmax(f,0,LL); p('L',LL,'N',N or 'many','capacity',f(z),'error',1-z*z,'volume',1-z/LL)
p('== s5: rented, errors V_N/2k')
def VN(N,k): return brentq(lambda V:np.sqrt(2*k/V)-1+(1-V)/(N*(2-V)-(1-V)),2*k*(1+1e-12),1-1e-12)
for k in (.18,.1,.05,.01,.001): p('k',k,[f'{VN(N,k):.4g}' for N in (1,2,3,10)],'V1',V1(k),'2k',2*k)
p('constant elasticity .5: (1-e)^(-2/3)',.5**(-2/3))
p('== s6: V0=1, Sigma=1 (a=1/2)')
for LL in (.9,.8,.6,.55):
    for k in (.05,.01,.001,1e-6):
        VP=2*k/(LL**2+2*k); f=lambda V:s(V)*(.5+k/V)-LL; VR=brentq(f,2*k,1-LL**2) if f(2*k)>0 else np.nan
        p('L',LL,'k',k,'2k',2*k,pct(2*k),'V_P',VP,pct(VP),'V_R',VR,pct(VR),'V_L',1-LL**2,'ratio',VR/VP,'limit',LL**2/(2*LL-1))
k=.01;V=.05;p('at 2k=.02, V=.05: revenue/least cost',np.sqrt(V/2/k),'least net loss',s(V)*np.sqrt(2*k/V),'loss without refund',s(V),'share handed back',1-np.sqrt(2*k/V),'volume',D(s(V)*np.sqrt(2*k/V)))
p('revenue/least cost at V=3k,20k',np.sqrt(1.5),np.sqrt(10))
