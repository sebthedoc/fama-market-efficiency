# Many markets at once (one array entry = one market). Same model as shapes/own_check9.py: every trade is booked, debt after trading must not pass
# min(l*Pv*U', C), Pv follows P with delay tau; nearest price that clears. If no price clears, or own money is gone, all credit units are sold: P=1-s.
import numpy as np
NAMES='l gam a v C mu kap'.split()
def draw(N,seed=5):
    r=np.random.default_rng(seed); u=lambda a,b:r.uniform(a,b,N)
    return dict(l=u(.3,.9),gam=u(.3,1.5),a=u(.03,.3),v=u(.2,1.2),C=u(.05,1.),mu=u(.02,.4),kap=u(0,4))
def run(q,add={},T=60,dt=.004,tau=.02,d=.04,c=.015,z=.015,keep=5):
    N=len(q['l']); l,gam,a0,v,C0,mu,kap=(np.array(q[k],float) for k in NAMES); C=C0.copy()
    B=np.full(N,.01);S=1-B;P=1+v*B;Pv=P.copy();U=P-1;s=np.zeros(N);D=np.minimum(l*P*U,C);top=P.copy();cost=P.copy();pipe=[];E=[];br=np.zeros(N,int)
    lag=int(add['delay']/dt) if 'delay' in add else 0; stop=np.zeros(N,bool); fled=np.zeros(N)
    for i in range(int(T/dt)):
        if i%keep==0: E.append(P-1)
        top=np.maximum(top,P); drop=1-P/top
        I=gam*B*S
        if 'fewer' in add: I=I*np.where(drop>add['fewer'],add.get('left',0.),1)          # newcomers after a fall
        a=np.where(P<cost,add['hold']*a0,a0) if 'hold' in add else a0                      # owners who do not sell at a loss
        if 'halt' in add: stop|=drop>add['halt']; C=np.where(stop,np.minimum(C,add.get('cut',1.)*C0 if add.get('cut') else D),C0)   # lenders stop at once
        own=P*U-D; out=(a*own+c*P*U+(d+z)*D-d*U-v*I)*dt
        if 'flee' in add:      # after a fall of 'flee' from the top the share 'who' of all believers leaves, spread over 'over' years; the rest go on as before
            on=(drop>add['flee'])|(fled>0); n_=max(1,round(add.get('over',0.)/dt)); f=1-(1-add['who'])**(1/n_); go=np.where(on&(fled<n_-.5),f,0.); fled=fled+np.where(on,1,0)
            # those who leave sell THEIR units at the new price and take their debt with them (books mended 26 Dec: before, they were paid out at the old price by those who stayed)
            if add.get('oldbooks'): out=out+go*own; B=B*(1-go)
            else: out=out*(1-go); U=U*(1-go); D=D*(1-go); B=B*(1-go)
        if I is not None: w=np.where(U>1e-9,np.minimum(1,v*I*dt/np.maximum((1-l)*P*U,1e-9)),1); cost+=w*(P-cost)
        B=B+dt*(I-a*B); S=S-dt*I
        g=np.maximum(-1,kap*(P-1))-s                                                        # wish to build (above 0) or let wear out (below 0)
        if lag:
            pipe.append(mu*np.maximum(g-add.get('see',0)*0,0)*dt); s=s+(pipe[i-lag] if i>=lag else 0)+mu*np.minimum(g,0)*dt*add.get('wear',1.)
        else: s=s+dt*mu*(np.maximum(g,0)+np.minimum(g,0)*add.get('wear',1.))                # wear<1: units last longer than they take to build
        Pv=Pv+(P-Pv)*dt/tau; k=s-1-U; best=np.full(N,np.nan)
        def tr(b,cc,low):
            nonlocal best
            X=b*b-4*cc; rt=np.sqrt(np.maximum(X,0))
            for sg in (-1,1):
                p=(-b+sg*rt)/2; L=l*Pv*(p-1+s); ok=(X>=0)&(p>0)&(p-1+s>=-1e-12)&((L<=C+1e-12) if low else (L>=C-1e-12))
                best=np.where(ok&(np.isnan(best)|(abs(p-P)<abs(best-P))),p,best)
        tr(k-l*Pv,D+out-l*Pv*(s-1),True); tr(k,D+out-C,False)
        n=np.where(np.isnan(best),1-s,best); Un=np.maximum(n-1+s,0); Dn=np.maximum(D+out+n*(Un-U),0)
        bad=np.isnan(best)|(n*Un-Dn<0); br+=bad&(U>1e-3)
        n=np.where(bad,np.maximum(1-s,.01),n); Un=np.where(bad,0,Un); Dn=np.where(bad,0,Dn); Pv=np.where(bad,n,Pv); P,U,D=n,Un,Dn
    return np.array(E),dt*keep,br
def judge(E,h):
    # R: 10-90 of the top takes 3 years or more, at most 15 % of it in a month. F: half of the whole fall in a month. B: .1 or more below, 90-10 back 3 years or more
    n,N=E.shape; m=max(1,round(1/12/h)); R=np.zeros(N,bool);F=R.copy();H=R.copy(); X=np.zeros((N,5))
    for j in range(N):
        e=E[:,j]; t=e.argmax(); top=e[t]
        if top<.05: continue
        b=t+e[t:].argmin(); low=e[b]; f=lambda x:np.argmax(e[:t+1]>=x*top)
        up=(f(.9)-f(.1))*h; r=e[:t+1]; mu_=(r[m:]-r[:-m]).max()/top if t>m else 1
        y=e[t:b+1]; md=(y[:-m]-y[m:]).max()/(top-low) if b-t>m else 1.
        bk=0.
        if low<-.01:
            z=e[b:]; i9=np.argmax(z>=.9*low); i1=np.argmax(z>=.1*low) if (z>=.1*low).any() else len(z); bk=(i1-i9)*h
        R[j]=up>=3 and mu_<=.15; F[j]=md>=.5; H[j]=low<=-.1 and bk>=3; X[j]=top,up,md,low,bk
    return R,F,H,X
