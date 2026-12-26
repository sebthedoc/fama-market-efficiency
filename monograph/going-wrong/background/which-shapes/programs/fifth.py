# Own short check of W4, no loans, other code than engine.py: U' = (v I + d U)/P - (a+c)U, P = 1+U-s. The share x of believers leaves at once when P is 5 %
# below its top. After that nothing is simulated for x=1: the three marks are read from W4 and W1 alone. For x<1 the path is followed on.
import numpy as np
from engine import draw,NAMES
q=draw(2000); g,a,v,mu,kap=(q[k] for k in ('gam','a','v','mu','kap')); d,c=.04,.015; dt=.002; T=60; N=2000
def go(x,wear):
    B=np.full(N,.01);S=1-B;U=v*B;s=np.zeros(N);P=1+U-s;top=P.copy();done=np.zeros(N,bool);keep=[];st=np.zeros((N,3));tl=np.zeros(N)
    for i in range(int(T/dt)):
        P=1+U-s; top=np.maximum(top,P); hit=(~done)&(P<.95*top)
        st[hit]=np.c_[P-1,s,top-1][hit]; tl[hit]=i*dt; done|=hit
        U=np.where(hit,U*(1-x),U); B=np.where(hit,B*(1-x),B); P=1+U-s
        if i%10==0: keep.append(P-1)
        I=g*B*S; U=U+dt*((v*I+d*U)/P-(a+c)*U); B=B+dt*(I-a*B); S=S-dt*I
        w=np.maximum(-1,kap*(P-1))-s; s=s+dt*mu*np.where(w>0,w,w*wear)
    return np.array(keep),st,done
for wear in (1.,.1):
    E,st,done=go(1.,wear); e,s,top=st.T; h=dt*10; m=round(1/12/h); R=np.zeros(N,bool)
    for j in np.where(done)[0]:
        y=E[:,j]; n=y[:].argmax(); f=lambda z:np.argmax(y[:n+1]>=z*top[j]); r=y[:n+1]
        R[j]=top[j]>.05 and (f(.9)-f(.1))*h>=3 and (r[m:]-r[:-m]).max()<=.15*top[j]
    F=(e+s)>=.5*(top+s); H=(s>=.1)&(np.log(9)/(mu*wear*(1+kap))>=3)
    print('wear',wear,'x=1, marks read from the formulas: calm',(R&done).sum(),'sudden',(F&done).sum(),'hole',(H&done).sum(),'all three',(R&F&H&done).sum())
    for x in (.9,.75,.5):
        need=x*s-(1-x)*e>=.1
        print('   x',x,'markets where the price lands .1 or more below at once',(need&done).sum(),' of them calm',(need&R&done).sum())
