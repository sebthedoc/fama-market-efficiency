"""All numbers of the examples in work 4 that are our own sums. Floating point. python3 check.py > check.out"""
import numpy as np
from math import exp,log,sqrt,erfc,pi
from scipy.optimize import brentq,minimize_scalar
P=lambda *a:print(*[('%.4g'%x if isinstance(x,float) else x) for x in a])
P('== the band (wh:thm:band): largest gap / money in the position')
for h in (.034,.10): P('h',h,'days 1,3,10 years:',*[exp(h*t)-1 for t in (1.,3.,10.)],' price 100: low, high at 3 y',100*exp(-3*h),100*exp(3*h))
P('random day: low, high for value 100, h=.034, d=.25:',.25*100/(.25+.034),.25*100/(.25-.034),' d=.04:',4/(.074),4/(.006))
P('Palm: fee .41, nine months, 95.06 $, 1.525 shares: on current price',95.06*(1-exp(-.41*.75))*1.525,'on first price',95.06*.41*.75*1.525,'of 73:',95.06*(1-exp(-.41*.75))*1.525/73,95.06*.41*.75*1.525/73)
P('fund: fee .01 payout .04 forever',.01/.05,'last day 10 y',.2*(1-exp(-.5)),'2 y',.2*(1-exp(-.1)))
P('== ruin (reflection): b/(s sqrt t)')
R=lambda b,s,t:erfc(b/(s*sqrt(t))/sqrt(2))
P('4x: 1y,3y,3 months',R(.25,.15,1),R(.25,.15,3),R(.25,.15,.25),' 2x 3y',R(.5,.15,3))
# leaves when gap closed by .10: hit +.25 before -.10 within 3 years, series
b,c,s,t=.25,.10,.15,3;L=b+c
u=c/L+sum(2/(n*pi)*(-1)**n*np.sin(n*pi*c/L)*exp(-(n*pi*s/L)**2*t/2) for n in range(1,200)); P('4x, leaves after closing 10, 3y',float(u))
P('== a push that ebbs (wh:thm:dry), value 100, gap 40, half life 2 years')
nu=log(2)/2
for h in (.034,.10):
    x=h*100/(nu-h); P('nu',nu,'h',h,'threshold x*',x)
    if x<40: ts=log(40/x)/nu; P('  correctors go home at',ts,'price at start',(100+x)*exp(h*ts))
P('== bounded wage: share left at H=4/a',(1-exp(-4))/4,' H=1/a',1-exp(-1))
P('== efficient error, a=.5, Sigma=V0=1, D=(1-l/L)+, k=.001, w=1')
k,a,S,V0=.001,.5,1.,1.
def mk(L):
    tau=lambda V:sqrt(max(2*k*(S/V-2*a),0)); s=lambda V:sqrt(max(S-2*a*V,0)); G=lambda l:L/2*max(1-l/L,0)**2
    return tau,s,G
for L in (2.,.8):
    tau,s,G=mk(L); J=lambda V:G(tau(V))-V; VP=2*k*S/(L*L+4*a*k)
    r=min((minimize_scalar(lambda V:-J(V),bounds=(lo,hi),method='bounded',options=dict(xatol=1e-12)) for lo,hi in ((VP,.2),(.2,1))),key=lambda r:r.fun); V=float(r.x)
    net=lambda V:s(V)*(.5+k/V); g=np.linspace(2*k,.999,400001); q=np.array([ (G(net(v))-v) if net(v)<L else -9 for v in g[::20]]);i=int(q.argmax());v=float(g[::20][i])
    P('L',L,'best share: V',V,'payers gain',G(tau(V)),'total',J(V),'share',1-sqrt(2*k/V),'| free entry open',s(2*k)<L,'gain',G(s(2*k)),'total',J(2*k) if s(2*k)<L else -V0,'| levy V',v,'gain',G(net(v)),'total',float(q[i]))
P('threshold w0',S*(1-sqrt(1-2*k)/2)/(4*k*sqrt(1-2*k)))
P('fixed volume 1: w* = 4 sqrt(ak)/V0',4*sqrt(a*k),' k^(1/3) law',(S*k/2)**(1/3))
for N in (1,2,5,50):
    f=lambda V:sqrt(2*k/V)-1+(1-V)/(N*(2-V)-(1-V)); V=brentq(f,2*k*1.0000001,.999999) if N>1 else (2*k)**(1/3); P('N',N,'V_N',V,'loss / toll',sqrt(V/(2*k)))
P('== other equilibria, a=Sigma=sz=T=1, eta=7')
c=lambda V:sqrt(1-2*V); eT=lambda V:1/(2*V*V)-1/c(V); m=lambda V:1/(2*V*V)+1/c(V)
v=brentq(lambda V:eT(V)-7,.01,.4999); mn=minimize_scalar(m,bounds=(.05,.4999),method='bounded'); vm=brentq(lambda V:m(V)-7,.05,mn.x); vp=brentq(lambda V:m(V)-7,mn.x,.499999)
P('errors/V0',2*v,2*vm,2*vp,'min m',float(mn.fun)); Tp=.5*c(v)/v**2; P('rebate: capacity to pretend',Tp,'r',.5-.5/Tp); WT=lambda V:c(V)-c(V)**2/(2*V); hat=brentq(eT,.05,.4999); P('peak error/V0',2*hat,'net bill',WT(hat)-WT(v))
P('delay: share saved at most',1-4/pi**2)
P('ruin by years, 4x and 2x:',*[R(b,.15,u) for b in (.25,.5) for u in (1.,3.,5.,10.)])
# report rule (wh:prop:safe) by the auction model with two rivals: Kyle steps, value announced with prob 1-q after each auction
def duo(q,n):
    # stationary linear equilibrium, share r of variance left per auction; found by iterating the value function A of one insider, noise 1
    # order beta*(v-p) each: lam=n b s/(n^2 b^2 s+1), r=1/(n^2 b^2 s+1); scale s: b=B/sqrt(s), lam=L sqrt(s), A=al/sqrt(s)
    f=lambda B:B*0
    def res(B):
        r=1/(n*n*B*B+1); L=n*B*r; m=1-(n-1)*L*B     # what is left of the error before her own order moves it
        # J=max x(m e-L x)+q A' (m e-L x)^2, A'=al/sqrt(r); first order: x=(m)(1-2 q A' L)/(2L(1-q A' L)) e
        # al = B(m-L B)+q al/sqrt(r) (m-L B)^2, e=1
        g=(m-L*B)**2*q/sqrt(r); al=B*(m-L*B)/(1-g); k=q*al/sqrt(r)
        return m-2*L*B-2*k*L*(m-L*B), r, al
    g=np.geomspace(1e-4,3,20001); v=[res(B)[0] for B in g]
    for i in range(len(g)-1):
        if v[i]*v[i+1]<0 and abs(v[i])<1:
            B=brentq(lambda B:res(B)[0],g[i],g[i+1]); _,r,al=res(B)
            if al>0: return r,al
P('== reports: error/variance f_n and gain b_n (Lemma DR0), auctions per life of the secret 10, 100, 1000')
for D in (.1,.01,.001):
    q=exp(-D); (r1,a1),(r2,a2)=duo(q,1),duo(q,2); f1,f2=(1-q)/(1-q*r1),(1-q)/(1-q*r2)
    P('spacing',D,'f1',f1,'f2',f2,'b2/b1',a2/a1,'| a report that leaves half and drives one of two out: error',f2,'->',(f1 if a1*sqrt(.5)>a2 else 1.)*.5)
