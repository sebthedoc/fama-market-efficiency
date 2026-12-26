# Own check by the lead of the decisive points in SWINGS_REPORT.md. Heun steps; error e = push less extra units.
import math
def run(a=1.,w=1.,k=.5,L=5.,F0=.2,T=400.,dt=.01,win=lambda e,F:0.,q=0.,M=1.,C0=None,chain=False,p=1.,lose=None):
    N=max(1,round(L/dt)); F,V,Z,U=F0,0.,0.,0.; E=[]
    def f(F,V,Z,U,ed):
        e=p*(F+q*Z-V)/(1-q)         # S=Z+e, S'=-S/M+e'  ->  Z'=-(Z+e)/M ; e=F+qS-V
        inn=k*(U if chain else ed)
        if C0 is not None: inn=max(-w*C0,inn)
        am=a if (lose is None or F>0) else lose
        return e,-am*F+win(e,F),inn-w*V,-(Z+e)/M,(e-U)/L
    for i in range(int(T/dt)):
        ed=E[i-N] if i>=N else 0.
        e,a1,b1,c1,d1=f(F,V,Z,U,ed); E.append(e)
        if abs(e)>1e7: return E,'without end at t=%.0f'%(i*dt)
        ed2=E[i+1-N] if i+1>=N else 0.
        _,a2,b2,c2,d2=f(F+dt*a1,V+dt*b1,Z+dt*c1,U+dt*d1,ed2)
        F+=dt*(a1+a2)/2;V+=dt*(b1+b2)/2;Z+=dt*(c1+c2)/2;U+=dt*(d1+d2)/2
    return E,''
def show(name,r):
    E,s=r;h=len(E)//2;A=E[h:3*h//2];B=E[3*h//2:]
    m=lambda x:max(abs(y) for y in x)
    print('%-58s'%name, s or 'last quarter/third %.3g  low %.3f high %.3f mean %+.4f'%(m(B)/max(m(A),1e-300),min(B),max(B),sum(B)/len(B)))
lin=lambda b:(lambda e,F:b*e)
show('no followers, n .5 k .3 L 12',run(k=.3,L=12,win=lin(.5)))
for L in(2,12): show('followers q .4 M 10, n .5 k .3 L %d'%L,run(k=.3,L=L,win=lin(.5),q=.4,M=10,T=300))
for L in(3,25,200): show('one step, a 1 w .05 n .95 k .049 mean delay %d'%L,run(w=.05,k=.049,L=L,win=lin(.95),chain=True,T=1200,dt=.02))
for p in(.7,.75): show('correctors leave p=%.2f, n .9 k .5 L 15 (border .714)'%p,run(L=15,win=lin(.9),p=p,T=600))
show('no cut below usual building: n .5 k .8 L 20',run(k=.8,L=20,win=lin(.5),C0=1.,T=1600))
show('  same n 1.1 k .5 L 3.5 start .2',run(L=3.5,win=lin(1.1),C0=1.,T=800))
show('  same start 25',run(L=3.5,win=lin(1.1),C0=1.,F0=25.,T=800))
pool=lambda b:(lambda e,F:b*e*(1-F*F))
for L in(3.2,5,8):
    for F0 in(.05,.99): show('pool, n .9 k .5 L %.1f start %.2f'%(L,F0),run(L=L,win=pool(.9),F0=F0,T=800))
bw=lambda e,F:e*(.4+1.5*e*e)*(1-F*F/9)
for F0 in(.6,.8): show('winning rises with the error, sum .8, start %.1f'%F0,run(k=.4,win=bw,F0=F0))
asy=lambda bm:(lambda e,F:(.9 if e>0 else bm)*e*(1-F*F))
show('pool, pessimists won at .7',run(win=asy(.7),T=800)); show('pool, pessimists leave at .8',run(win=pool(.9),lose=.8,T=800))
