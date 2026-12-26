"""Correctors who trade at every moment, also inside a run (no delay anywhere), fixed units, loan share l and no total.
Along a run x = L exp(u - L e) and the money paid stays: H(e) = (1-l)P(1-Lx) - l(e+x). The markets are those drawn by 'half_share.py corr 1 4000 draw'."""
import numpy as np,math,sys
from multiprocessing import Pool
z=np.load('hs_draw.npz');K=[k for k in z.files]
def one(i):
    q={k:float(z[k][i]) for k in K};a=1.;l,L,e0,y,om,v,c,d,g=(q[k] for k in('l','L','e0','y','om','v','c','d','g'));h=q['h'];mid,wid,kd,b0=q['mid'],q['wid'],q['kind'],q['b0']
    s0=1/(1+math.exp(min(50,4*mid/wid)))
    def b(e): return b0+h*e/(1+e*wid) if kd==0 else b0+h*(1/(1+math.exp(-max(-50,min(50,(e-mid)/wid*4))))-s0)
    B=.9;e=min(e0,.5*v);w=max(q['w'],1e-3) ;x=0.;t=0.;dt=.004;runs=0;last=0.;abv=0.;ab2=0.;T=300.
    while t<T:
        P=1+e;U=e+x;bb=b(e);f=v*B*bb*(1-B)-a*(1-l)*P*U+U*(d-c*P)-g*l*P*U
        B+=dt*B*(bb*(1-B)-a);m=f*dt;t+=dt
        if e>e0:
            abv+=dt;ab2+=dt*(t>T/2);w2=w*math.exp((L*y*(e-e0)-om)*dt);m-=(1-l)*P*L*(w2-w);w=w2;x=L*w
        elif x>=L*w*(1-1e-12) and x>0: w*=math.exp(-om*dt)
        else: w*=math.exp(-om*dt*(x/(L*w) if w>0 else 0))
        n=0;start=e
        while abs(m)>1e-13 and n<200000:
            n+=1
            if e==e0 and ((m>0 and x<L*w) or (m<0 and x>0)):
                dx=m/((1-l)*(1+e0));nx=max(0.,min(L*w,x+dx));m-=(nx-x)*(1-l)*(1+e0);x=nx;continue
            up=m>0;st=.0005*(1 if up else -1);n2=e+st
            if up and e<e0<n2 or (not up) and e>e0>n2: n2=e0
            if n2<=0: e=0.;x=0.;break
            X=x if e>=e0 and n2>=e0 else 0.;em=(e+n2)/2;Xm=X*math.exp(-L*(em-e));H=(1-l)*(1+em)*(1-L*Xm)-l*(em+Xm);dm=H*(n2-e)
            if H>0 and abs(dm)>=abs(m): n2=e+m/H;dm=m
            nw=w*math.exp(-L*(n2-e)) if X>0 or (e>=e0 and n2>=e0) else w
            m-=dm;w=nw;e=n2
            if e>e0: x=L*w
            if e>60: return i,'no height',t
        if e-start>.02: runs+=1;last=t
        if B<1e-4: return i,'dies %.0f'%t,'runs',runs,'last %.0f'%last,'above e0 %.2f'%abv,'om %.3f'%om,'l %.2f'%l
    return i,'LIVES','runs',runs,'last %.0f'%last,'above e0 %.2f, second half %.2f'%(abv,ab2),'B %.3f e %.3f e0 %.3f w %.3g'%(B,e,e0,w),'om %.3f'%om,'l %.2f'%l
if __name__=='__main__':
    om=z['om'];N=int(sys.argv[1]);A=[i for i in range(len(om)) if om[i]==0][:N];D=[i for i in range(len(om)) if om[i]>0][:N]
    with Pool(3) as p:
        for name,S in(('lasting money',A),('money that drains',D)):
            R=list(p.imap_unordered(one,S));dead=[r for r in R if 'dies' in r[1]]
            print(name,': markets',len(R),'belief dies in',len(dead),'markets with runs',sum(r[3]>0 for r in dead),'most runs',max(r[3] for r in dead))
            for r in R:
                if r not in dead: print('  ',*r)
