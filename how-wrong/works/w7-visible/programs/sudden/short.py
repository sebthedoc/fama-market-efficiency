"""Short total wealth. Part 1: leading order (small theta*e), closed forms. Part 2: wealth held still, any theta*e,
value v of being before the stroke (v=1 after it), risk aversion g."""
import numpy as np
from ample import solve,loss
def lead(x,a,l):
    """eps=nu e/h, r=rate while open over nu, state"""
    x1=1/(1+l);amp=lambda x:1/l-(1/l-x1)*(x/x1)**-l if l else 1+np.log(x)
    if x<=x1: return x,1.,0
    if a>=x-amp(x): return amp(x),1/amp(x)-l,1
    from scipy.optimize import brentq
    xb=brentq(lambda s:s-amp(s)-a,x1,x);p=l+1/a;q=1/(1+a*(1+l))
    eps=q*x+(amp(xb)-q*xb)*(x/xb)**-p
    return eps,(x/eps-1)/a-l,2
def still(fmax,KA,w,g,chi,la,nu,n=20000):
    """march in ln f from the edge; returns f,E,m,v,state,position"""
    from ample import edge
    f0=edge(w,g,chi,la,nu);T=np.linspace(0,np.log(fmax/f0),n);d=T[1];E,v=f0,1.;out=[]
    def rhs(f,E,v):
        ths,ms=solve(E,w,g,chi,la/v);th=(f-E)/KA
        if th<=ths: return ms/nu,la*(1-v)/nu,ms,ths,1
        y=1+th*E;m=g*th*w*w-la*E*y**-g/v
        return m/nu,((1-g)*v*(th*m-.5*g*th*th*w*w-chi)+la*(y**(1-g)-v))/nu,m,th,2
    for t in T:
        f=f0*np.exp(t);a=rhs(f,E,v);out.append((f,E,a[2],v,a[4],a[3]))
        b=rhs(f*np.exp(d/2),E+d/2*a[0],v+d/2*a[1]);E+=d*b[0];v+=d*b[1]
    return np.array(out)
def wealth_still(k,n):
    w,g,chi,la,nu=((.25,3,.02,.5,.2),(.25,3,.02,.1,.2),(.25,3,.05,.1,.05),(.25,5,.02,.5,.5),(.1,3,.02,.5,.2))[k]
    print('wealth still, any theta*e: w,g,chi,la,nu',w,g,chi,la,nu,'steps',n,'\n  (e/f, open rate/nu, v, state) at K/A=.03,.1,.3,1,3,10,30')
    O=[still(5.,KA,w,g,chi,la,nu,n) for KA in (.03,.1,.3,1,3,10,30)]
    for f in (.5,1.,2.,5.):
        print('  f',f,[tuple(round(float(np.interp(f,o[:,0],c)),3) for c in (o[:,1]/o[:,0],o[:,2]/nu/o[:,1],o[:,3],o[:,4])) for o in O])
    R=np.array([o[:,2]/o[:,1] for o in O]);G=np.array([o[:,1] for o in O])
    print('  open rate never rises with wealth:',bool((np.diff(R,axis=0)<=1e-6).all()),'largest rise %.1e;'%np.diff(R,axis=0).max(),'gap never rises with wealth:',bool((np.diff(G,axis=0)<=1e-6).all()),'largest rate/nu %.3f, least %.3f'%(R.max()/nu,R.min()/nu))
if __name__=='__main__':
    import sys
    if len(sys.argv)>1: wealth_still(int(sys.argv[1]),int(sys.argv[2]));sys.exit()
    A=(.03,.1,.3,1,3,10,30)
    for l in (0,.5,2):
        print('leading order, la/nu',l)
        for x in (1.5,3,8,30):
            R=[lead(x,a,l) for a in A];print('  x',x,'e/f',[round(float(r[0]/x),3) for r in R],'rate',[round(float(r[1]),3) for r in R],'state',[r[2] for r in R])
            assert all(R[i][1]>=R[i+1][1]-1e-9 for i in range(len(A)-1)) and all(R[i][0]>=R[i+1][0]-1e-9 for i in range(len(A)-1))
        # expected time (units 1/nu) until gap below half its first size or gone; and below a fixed size
        from scipy.optimize import brentq
        def T(x,a,c): return np.log(x/brentq(lambda s:lead(s,a,l)[0]-c,1e-9,x))
        ex=lambda t:t if l==0 else (1-np.exp(-l*t))/l
        for x in (8,30):
            print('  x',x,'until half or gone',[round(float(ex(T(x,a,lead(x,a,l)[0]/2))),3) for a in A],'until below eps=.7/(1+l)*.5',[round(float(ex(T(x,a,.35/(1+l)))),3) for a in A],'until below eps=1.3/(1+l)',[round(float(ex(T(x,a,1.3/(1+l)))),3) if lead(x,a,l)[0]>1.3/(1+l) else 0 for a in A])
