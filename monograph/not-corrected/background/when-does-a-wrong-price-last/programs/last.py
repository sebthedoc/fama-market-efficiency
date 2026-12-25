"""Part 1. (A) fixed units, money that drains; (B) units that answer, no correctors. b0<a. Does an error last from random starts, and what do the tests say?"""
import numpy as np,sys
from market import *
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 3); m,s=300,14; rep=lambda x:np.repeat(x,s)
b0=rng.uniform(.3,.97,m*6);beta=rng.uniform(1,9,m*6)
if sys.argv[1]=='A':
    e1,e2=roots(b0,beta,1.); ok=np.flatnonzero((e2-e1>.08)&(e1>0))[:m]; b0,beta,e1,e2=(q[ok] for q in(b0,beta,e1,e2)); m=len(ok)
    f=rng.uniform(.02,.8,m); ec=e1+f*(e2-e1); g=rng.uniform(.15,.95,m); half=rng.random(m)<.6
    e0=np.where(half,e1*rng.uniform(.4,1,m),ec*g); y=rng.uniform(.2,2,m); L=rng.uniform(.3,.95,m); om=L*y*(ec-e0)
    b=b0+beta*ec;x=1-1/b-ec;R=beta*(b-1)/b**2;st=R<(1-L*x)*(b-1)+L*x*y
    p={k:rep(q) for k,q in dict(b0=b0,beta=beta,e0=e0,y=y,L=L,om=om,mu=0*b0+1,rho=0*b0).items()}
    B=rng.uniform(.02,1,(m,s));w=10**rng.uniform(-3,1,(m,s)); B[:,0]=1-1/b+1e-3;w[:,0]=x/L; B[:,1]=e2;w[:,1]=1e-3
    B=B.ravel();w=w.ravel(); S,D,lo,hi=run([B,0*B,u0(B,0*B,w,p)],p,500,.05,rep(e1)); al=(~D).reshape(m,s); rnd=al[:,2:].any(1);near=al[:,0];drop=al[:,1]
    G=e0<=e1; print("A. fixed units, draining money, (T) holds, sets",m)
    print("  k/y > e1:",(~G).sum(),"sets, lasts from random starts",(~G&rnd).sum(),"; every start with v B>e1 lasts:",np.all(al[~G][(B.reshape(m,s)>e1[:,None]*1.001)[~G]]))
    for nm,q in(("gap k/y<e1<e_c, level steady",G&st),("gap, level not steady",G&~st)):
        print("  %s: %d sets | lasts from a random start %d | motion of the first money lasts %d | near the level %d | random and first money agree %d"%(nm,q.sum(),(q&rnd).sum(),(q&drop).sum(),(q&near).sum(),(q&(rnd==drop)).sum()))
    q=G&~st&rnd; print("  lasting though not steady, in the gap: ratio R/right side",np.round((R/((1-L*x)*(b-1)+L*x*y))[q][:12],3)," swings",np.round((hi-lo).reshape(m,s)[q].max(1)[:12],3))
    q=G&~st&~rnd; print("  dying, ratio R/right side: smallest",np.round(np.sort((R/((1-L*x)*(b-1)+L*x*y))[q])[:8],3))
if sys.argv[1]=='B':
    rho=rng.uniform(.1,5,m*6); sg=1+rho; e1,e2=roots(b0,beta,sg); ok=np.flatnonzero((e2-e1>.02)&(e1>0))[:m]; b0,beta,e1,e2,rho,sg=(q[ok] for q in(b0,beta,e1,e2,rho,sg)); m=len(ok)
    b=b0+beta*e2;R=beta*(b-1)/b**2;muH=(R-(b-1))/sg; mu=np.where(muH>0,muH*rng.uniform(.5,1.3,m),rng.uniform(.02,1,m)); st=mu>muH; f1,f2=roots(b0,beta,1.)
    B1,B2=sg*e1,sg*e2; q_=(1-B1)/sg; soft=q_<(1-B2)*(1-2*B2)+(2-3*B2)*(B2-B1)
    H=rho*f2/sg; g=np.linspace(0,1,2001)[:,None]; free=((b0+beta*g)*(1-g-H)).max(0)>1
    # necessary test when not steady: integral of kappa between points of equal potential becomes negative
    mm=mu*sg; Bg=np.linspace(1e-6,1-1e-6,20001)
    nec=np.zeros(m,bool)
    for i in range(m):
        Phi=beta[i]*Bg-1/(1-Bg)-mm[i]*np.log(Bg/(1-Bg)); Fm=(b0[i]+beta[i]*Bg/sg[i])*(1-Bg)-1; dU=-mm[i]*Fm/(Bg*(1-Bg)**2); U=np.concatenate([[0],np.cumsum((dU[1:]+dU[:-1])/2*np.diff(Bg))])
        l=(Bg>=B1[i])&(Bg<=B2[i]);r=Bg>=B2[i]; Ul,Ur=U[l][::-1],U[r]; lev=np.linspace(Ul[0],Ul[-1],400)[1:]; nec[i]=np.any(np.interp(lev,Ur,Phi[r])-np.interp(lev,Ul,Phi[l][::-1])<0)
    p={k:rep(q) for k,q in dict(b0=b0,beta=beta,e0=0*b0+9,y=0*b0+1,L=0*b0+.5,om=0*b0,mu=mu,rho=rho).items()}
    B=rng.uniform(.02,1,(m,s));h=rng.uniform(0,.8,(m,s))*rep(rho*f2/sg).reshape(m,s)*1.2; B[:,0]=B2+1e-3;h[:,0]=rho*e2; B[:,1]=B1+1e-4;h[:,1]=rho*e1
    B=B.ravel();h=h.ravel(); S,D,lo,hi=run([B,h,0*B-1e6],p,700,.08,rep(f1)); al=(~D).reshape(m,s); rnd=al[:,2:].any(1);near=al[:,0];drop=al[:,1]
    print("B. units that answer, no correctors, (T) holds, sets",m)
    print("  test free of speed holds:",free.sum()," of these lasting:",(free&rnd).sum())
    for nm,q in(("level steady",st),("not steady",~st)): print("  %s: %d sets | lasts from random %d | motion out of e1 lasts %d | near the level %d | agree %d"%(nm,q.sum(),(q&rnd).sum(),(q&drop).sum(),(q&near).sum(),(q&(rnd==drop)).sum()))
    q=~st; print("  not steady: necessary test allows",(q&nec).sum(),"; lasting among them",(q&nec&rnd).sum(),"; lasting where it forbids",(q&~nec&rnd).sum()); print("  soft birth sets not steady",(q&soft).sum(),"lasting",(q&soft&rnd).sum(),"; hard birth",(q&~soft).sum(),"lasting",(q&~soft&rnd).sum(),"; mu/mu_H of the lasting ones",np.round(np.sort((mu/muH)[q&rnd])[:10],3)); print("  soft birth, dying: largest mu/mu_H",np.round(np.sort((mu/muH)[q&soft&~rnd])[-6:],3))
