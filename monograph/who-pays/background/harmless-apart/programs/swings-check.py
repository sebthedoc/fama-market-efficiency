"""SWINGS.md: least delay, gains at the border, gains when limited people hold the swing, followers of finite memory."""
import cmath,math
def crit(n,kw,w,a=1.):
    b=n*a;k=kw*w;B=(a-b)**2+w*w-k*k;C=a*a*(w*w*(1-n)**2-k*k)
    v=math.sqrt((-B+math.sqrt(B*B-4*C))/2)
    z=-(1j*v+a-b)*(1j*v+w)/(k*(1j*v+a));L=(-cmath.phase(z)%(2*math.pi))/v
    return v,L
print('least delay, period in delays')
for n,kw in((.5,.8),(.7,.5),(.9,.5),(.9,.2),(1.1,.5)):
    v,L=crit(n,kw,1.);print(n,kw,'%.2f %.2f'%(L,2*math.pi/v/L),'makers k cos(vL)=%.4f, n-1=%.2f'%(kw*math.cos(v*L),n-1))
def run(n,k,w,L,T=600.,dt=.01,pool=True,F=.2,V=0.):
    N=round(L/dt);E=[];S=[];a=1.
    for i in range(int(T/dt)):
        e=F-V;ed=E[i-N] if i>=N else 0.
        dF=-a*F+n*a*e*(1-F*F if pool else 1);dV=k*ed-w*V
        F2,V2=F+dt*dF,V+dt*dV;e2=F2-V2;ed2=E[i+1-N] if i+1>=N else 0.
        S.append((F,dF));E.append(e)
        F+=dt*(dF-a*F2+n*a*e2*(1-F2*F2 if pool else 1))/2;V+=dt*(dV+k*ed2-w*V2)/2
    z=[i for i in range(len(E)//2,len(E)) if E[i-1]<0<=E[i]]
    if len(z)<2:return 'no swing'
    r=range(z[0],z[-1]);ee=sum(E[i]**2 for i in r)
    bel=-sum(E[i]*(S[i][1]+w*S[i][0]) for i in r)/ee;mk=k*sum(E[i]*E[i-N] for i in r)/ee
    return 'height %.2f believers %.3f buyers %.3f makers %.3f sum %.4f'%(max(E[z[0]:]),bel,w,mk,bel+w+mk)
print('limited people: gains per e^2')
for n,k,w,L in((.9,.5,1.,3.8),(.9,.5,1.,5),(.9,.5,1.,8),(.9,.5,1.,20),(.5,.8,1.,5),(.5,.8,1.,20),(.9,.1,.2,30),(.6,.35,.7,12)):
    print(n,k,w,L,run(n,k,w,L))
print('followers: smallest n+k/w at which some delay makes errors grow; n .5, q .4, a=w=1 (1-q = .6)')
for M in(1,3,10,30,100,1000):
    def need(M,n=.5,q=.4):   # least k/w: min over v of |1-qS-n(v)|*|iv+w|
        return min(abs(1-q*1j*v/(1j*v+1/M)-n/(1j*v+1))*abs(1j*v+1) for v in(10**(x/500) for x in range(-3000,1000)))
    print(M,'%.3f'%(.5+need(M)))
