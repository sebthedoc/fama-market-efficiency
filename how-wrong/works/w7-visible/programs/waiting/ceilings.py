"""Pay of a corrector who must be there all the time (section on waiting). Units: rates per year.
Y'=1-(1-beta)Y^2, Y(0)=1, time in 1/nu; N=ln((1+Y)/2)/2+int(Y-1)/2; pay = nu N/(b nu H).
Power utility: b=gamma-1, beta=b rho/gamma. CARA: g*pay, b=1, beta=rho. rho=s^2/(s^2+w^2), s^2=2 nu v."""
from math import sqrt,log,cosh,sinh,tanh,atanh,exp
def N(t,be,z2=1.,seen=False):
    if be>=1: Y=1+t; I=t*t/2
    else:
        q=sqrt(1-be); a=atanh(q); u=q*t+a; Y=tanh(u)/q
        lc=(q*t+log((1+exp(-2*u))/(1+exp(-2*a))))      # ln cosh u - ln cosh a
        I=lc/(q*q)-t
    return ((Y-1)*z2/4 if seen else .5*log((1+Y)/2))+I/2
def power(nu,H,g=3.,rho=1.): return nu*N(nu*H,(g-1)*rho/g)/((g-1)*nu*H)
def endless(nu,g=3.,rho=1.): return nu*(sqrt(g/(g-(g-1)*rho))-1)/(2*(g-1))
def cara(nu,H,rho=1.): return nu*N(nu*H,rho)/(nu*H)
def rho(nu,sd,w): return 2*nu*sd*sd/(2*nu*sd*sd+w*w)
if __name__=='__main__':
    print('ceiling/nu:',[(g,round(endless(1,g),3)) for g in (1.0001,2,3,5,10)])
    print('known stay, no news, nu H: CARA g*pay/nu, power gamma=3')
    for t in (.1,1,5,10,100,1000): print(' ',t,round(cara(1,t),3),round(power(1,t),3))
    print('gamma=3, no news, % of wealth a year; stay 1,3,5,10 years, endless')
    for nu in (.1,.2,.3,.5,1,2): print(' ',nu,'halves in %.1f years'%(log(2)/nu),[round(100*power(nu,H),1) for H in (1,3,5,10)],round(100*endless(nu),1))
    print('gamma=3, endless, with news: pay % for typical gap 10,20,30,50 %')
    for w,nu in ((.05,.2),(.25,.2),(.05,1),(.25,1)): print(' ',w,nu,[round(100*endless(nu,3,rho(nu,sd,w)),1) for sd in (.1,.2,.3,.5)])
    print('gap seen first, gamma=3, nu H=1, at 0,1,2,3 typical sizes:',[round(N(1,2/3,z*z,True)/2,3) for z in range(4)],'unseen',round(power(1,1),3))
