# a = mean F + [ (1/v) loop area of b(e) dPi + sum B'^2/(B(1-B)) dt ]/(a T)   over whole cycles
from debt import *
for q in(dict(a=.152,v=.176,b0=.105,beta=.669,sat=0,l=.895,d=.049,c=.018,z=.017,C=1.089),dict(a=.168,v=.498,b0=.032,beta=.468,sat=0,l=.901,d=.028,c=.014,z=.014,C=1.349)):
    m=M(**q);eb=m.eb();top=m.Pi(eb);bot=m.Pi(m.eC);p1=1-m.l;q2=1-2*m.l;B=.6;e=.05;pi=m.Pi(e);high=False;dt=.0005;t=0;rec=None;res=[];loss=0
    while t<140:
        b=m.b(e);dB=B*(b*(1-B)-m.a);dp=m.v*dB+m.a*(m.v*B-m.Lam(e))
        if rec: rec[0]+=m.F(e)*dt;rec[1]-=b*dp*dt/m.v;rec[2]+=dB*dB/(B*(1-B))*dt;rec[3]+=dt
        pi+=dt*dp;B+=dt*dB;t+=dt
        if not high:
            pi=max(pi,0)
            if pi>=top:
                high=True
                if rec: res.append(rec+[loss])
                if t>70: rec=[0,0,0,0];loss=0
        elif pi<=bot:
            high=False
            if pi<0:
                loss-=pi
                if rec: rec[1]-=m.b0*(-pi)/m.v
                pi=0.
        e=-1+math.sqrt(max(0,(1+m.eC)**2+2*(pi-bot))) if high else (-p1+math.sqrt(max(0.,p1*p1+2*q2*pi)))/q2
    F=sum(x[0] for x in res);T=sum(x[3] for x in res);A=sum(x[1] for x in res);V=sum(x[2] for x in res);Ls=sum(x[4] for x in res)
    # the loss refills Pi from bot to 0 at e=0: that piece cancels against the loss itself
    A+=Ls*m.b0/m.v
    print(f'cycles {len(res)}, years each {T/len(res):.2f}; a {m.a}; mean F {F/T:.4f}; area part {A/(m.a*T):.4f}; swing part {V/(m.a*T):.4f}; sum {F/T+(A+V)/(m.a*T):.4f}; lenders lose {Ls/T:.3f} of value a year; e_b {eb:.2f} runs to {solve(m.Pi,top,m.eC,50):.2f}, breaks at {m.eC:.2f}, to 0')
