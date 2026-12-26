from debt import *
import sys
def mF(m):  # fine, with the kink
    pts=[4*i/4000 for i in range(1,4001)]+([m.eC,m.eC*1.0001] if m.C else [])
    return max(m.F(e) for e in pts)
if sys.argv[1]=='jump':
    for l,C,v in((.8,.5,.55),(.7,1.5,1.),(.85,.3,.4),(.8,.9,.6)):
        m=M(a=.5,v=v,b0=.8,beta=3.,sat=0,l=l,d=.04,c=.01,z=.01,C=C);eb=m.eb()
        up=solve(m.Pi,m.Pi(eb),m.eC,50.);dn=solve(m.Pi,m.Pi(m.eC),0.,eb)
        for tau in(.02,.004):
            st,t,o=books(m,.1,.05,25,tau,tau/8);hs=[x[2] for x in o];tt=[x[0] for x in o]
            i=next((i for i,h in enumerate(hs) if h>eb*1.05),None);k=int(12*tau/(tau/8)) if i else 0
            print(f'l {l} C {C}: e_b {eb:.3f}; books tau {tau}:',None if i is None else f'passes at year {tt[i]:.2f}, {12*tau:.2f} years later {hs[min(i+k,len(hs)-1)]:.3f}',f'; by Pi {up:.3f}; end {hs[-1]:.3f}')
        # way down: start on the upper branch, belief gone
        m2=M(**{**{k:getattr(m,k) for k in('a','v','sat','l','d','c','z','C')},'b0':0.,'beta':0.})
        st,t,o=books(m2,.0,m.eC*1.1,25,.004,.0005);hs=[x[2] for x in o];i=next(i for i,h in enumerate(hs) if h<m.eC*.95)
        print(f'    way down from e_C {m.eC:.3f}: books 0.05 years later {hs[i+100]:.3f}, by Pi {dn if m.Pi(m.eC)>0 else 0:.3f}')
else:
    r=random.Random(int(sys.argv[2]));c={};ex=[];n=0
    while n<260:
        a=r.uniform(.1,1);m=M(a=a,v=r.uniform(.1,1.5),b0=a*r.uniform(0,.95),beta=a*r.uniform(1,40),sat=r.choice([0,0,.5,1.5,4]),l=r.uniform(.51,.92),d=r.uniform(.02,.06),c=r.uniform(.005,.03),z=r.uniform(0,.02),C=r.uniform(.02,1.5))
        if not m.fold: continue
        f=mF(m)/m.a
        if not .7<f<.995: continue
        n+=1
        for B,e in((.6,min(5,m.eC*1.5+.3)),(.95,m.eb()*.9)):
            st,t,u,dn,h=reduced(m,B,e,60/m.a,.02/m.a);k=(st,'%d+ jumps up'%min(u,3));c[k]=c.get(k,0)+1
            if st=='lasts': ex.append((u,dn,round(f,3),round(h[-1][2],3),{k:round(x,3) for k,x in m.__dict__.items() if k in('a','v','b0','beta','sat','l','d','c','z','C')}))
    print(c);print(*ex[:4],sep='\n')
