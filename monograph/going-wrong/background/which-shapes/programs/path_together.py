# One invented market without loans: the same rise, once with believers who go one by one, once with all of them leaving when P is 5 % below its top.
import numpy as np
g,a,v,mu,kap,d,c=.8,.1,.8,.1,2.,.04,.015
def path(x,wear=1.,dt=.0005,T=45):
    B,S,s=.01,.99,0.; U=v*B; top=1+U; done=False; out=[]
    for i in range(int(T/dt)):
        P=1+U-s; top=max(top,P)
        if x and not done and P<.95*top: out.append((i*dt,P,s)); U*=1-x; B*=1-x; done=True; P=1+U-s; out.append((i*dt,P,s))
        if i%50==0: out.append((i*dt,P,s))
        I=g*B*S; U+=dt*((v*I+d*U)/P-(a+c)*U); B+=dt*(I-a*B); S-=dt*I
        w=max(-1,kap*(P-1))-s; s+=dt*mu*(w if w>0 else w*wear)
    return out
def thin(o,k):
    r=[];l=None
    for t in o:
        if l is None or abs(t[k]-l[k])>.012 or t[0]-l[0]>=1.5: r.append(t); l=t
    return ' '.join('(%.2f,%.3f)'%(t[0],t[k]) for t in r)
for n,x,w in (('one by one',0,1.),('together',1.,1.),('together, units last',1.,.1)):
    o=path(x,w); P=np.array([t[1] for t in o]); print(n,'top %.3f at %.1f, lowest %.3f at %.1f, highest units %.3f'%(P.max(),o[P.argmax()][0],P.min(),o[P.argmin()][0],max(t[2] for t in o)))
    if x: j=[i for i in range(len(o)-1) if o[i][0]==o[i+1][0]][0]; print('  leaving at %.2f: %.3f to %.3f'%(o[j][0],o[j][1],o[j+1][1]))
    print('  price',thin(o,1))
