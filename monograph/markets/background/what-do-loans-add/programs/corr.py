from debt import *
def books2(m,B,e,T,tau,dt,W,L,k,y,om=0.):
    """believers' and correctors' books; correctors stake L w above e0, nothing below; lenders lag tau"""
    e0=k/y;Pv=1+e;U=e;Db=min(m.l*Pv*U,m.C);E=(1+e)*U-Db;w=W;x=0.;t=0.;o=[];ups=0
    while t<T:
        inn=m.v*B*m.b(e)*(1-B)*dt;E1=E*(1-m.a*dt)+inn+U*(m.d-m.c*(1+e))*dt-m.g*Db*dt
        w1=w+x*(y*e-k)*dt-om*w*dt;B+=dt*B*(m.b(e)*(1-B)-m.a);Pv+=dt*((1+e)-Pv)/tau
        def st(q): return L*max(0.,w1-x*(q-e)) if q>e0 else 0.
        def f(q,X=None):
            X=st(q) if X is None else X;Un=q+X
            return (1+q)*Un-min(m.l*Pv*Un,m.C)-U*(q-e)-E1
        # nearest crossing going from the old price, in fine steps
        q=e;h=.0005;s=f(q);n=0
        if s<0:
            while f(q)<0 and q<40:
                if q<=e0<q+h and f(e0)<0<=f(e0+1e-12): q=e0;break
                q+=h
        else:
            while f(q)>0 and q>0:
                if q>e0>=q-h and f(e0)<0: q=e0;break
                q-=h
            q=max(q,0.)
        if q==e0:   # stake in between
            X=(E1+U*(q-e)+m.l*0)/(1);lo,hi=0.,max(st(e0+1e-12),0.)
            for _ in range(40):
                mid=(lo+hi)/2
                if f(e0,mid)<0: lo=mid
                else: hi=mid
            X=lo
        else: X=st(q)
        w=max(0.,w1-x*(q-e));E=max(0.,E1+U*(q-e));U=q+X
        if q==0: U=0.;E=0. if E1-U*e<=0 else E
        if e<=m.eC<q: ups+=1
        e=q;x=X;Db=max(0.,(1+e)*U-E);t+=dt;o.append((t,B,e,w))
    return ups,o
if __name__=='__main__':
    m=M(a=.152,v=.176,b0=.105,beta=.669,sat=0,l=.895,d=.049,c=.018,z=.017,C=1.089)
    for W,k in((1e-9,.02),(.05,.02),(.5,.02),(.05,.004),(.5,.004)):
        u,o=books2(m,.9,.1,40,.02,.005,W,1.,k,.2);e2=[x[2] for x in o]
        print(f'correctors money {W}, cap e0 {k/.2:.2f}: passes upward {u}; last 10 years mean e {sum(e2[-2000:])/2000:.2f}, max {max(e2[-2000:]):.2f}; B {o[-1][1]:.2f}; money at the end {o[-1][3]:.3g}')
