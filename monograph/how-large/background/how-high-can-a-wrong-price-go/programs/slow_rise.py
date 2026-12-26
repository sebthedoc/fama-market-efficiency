# The rows of Section 1 through time: own money comes evenly over T years; payouts, interest, other income run.
import math
def rise(m,T,l=0.,C=math.inf,n0=.2,y=0.,d=.04,i=0.,back=1.,w0=0.,L=1.,p0=9e9,k=.005,om=0.,N=40000):
    # back = share of the net income that believers put into more units; a shortfall is always paid
    dt=T/N; n=n0; x=0.; p=1.; D=min(l*n0,C); w=w0; peak=1.; used=0.; short=None
    cash=dict(B=0.,O=0.,W=w0,I=0.,K=0.)     # K lenders, I issuer and outside income
    for j in range(N):
        inc=(d*n+y-i*D)*dt
        if inc<0 and short is None: short=p
        f=m/N+(back*inc if inc>0 else inc)
        # bettors
        tgt=L*max(w,0) if p>=p0 or x>0 else 0.
        dx=(tgt-x)*.2
        if dx>0 and p<p0: dx=0
        # clear at price 1+(n-n0)-x
        lo,hi=0.,8.
        def need(nn):
            q=1+nn-n0-(x+dx); return .5*(p+q)*(nn-n)-(min(l*max(q,0)*nn,C)-D)-f
        nn=n
        # smallest step that clears: secant on the local slope
        for _ in range(30):
            h=1e-6; g=(need(nn+h)-need(nn))/h
            if g<=0: nn=None; break
            z=need(nn)/g; nn-=z
            if abs(z)<1e-12: break
        if nn is None or nn<0:      # loans feed the rise: go up to the next price that clears
            nn=n
            while need(nn)<=1e-12 and nn<20: nn+=1e-3
            if nn>=20: return math.inf,math.inf,w,short
            u,v=nn-1e-3,nn
            for _ in range(50):
                c=.5*(u+v)
                if need(c)<=0: u=c
                else: v=c
            nn=v
        q=1+nn-n0-(x+dx); D=min(l*q*nn,C); n=nn
        w+= -x*(q-p)-dx*(q-p)/2+x*(d*(q-1)-k*q)*dt-om*max(w,0)*dt; x+=dx; p=q; peak=max(peak,p)
    return p,peak,w,short
if __name__=="__main__":
    Ts=(.5,2,5,10,20,40)
    def row(nm,**a): print(f"{nm:58s}"+"".join(f"{rise(T=T,**a)[1]:7.2f}" for T in Ts))
    print("peak price if the own money comes evenly over T years, T =",Ts)
    row("share m=.5, payouts spent",m=.5,back=0); row("share m=.5, payouts put back",m=.5)
    row("home m=.5 l=.8 C=.5 y=.02, surplus put back",m=.5,l=.8,C=.5,y=.02,d=.035,i=.055)
    row("same, surplus spent",m=.5,l=.8,C=.5,y=.02,d=.035,i=.055,back=0)
    row("same, no other income",m=.5,l=.8,C=.5,d=.035,i=.055,back=0)
    a=dict(l=.8,C=.5,d=.035,i=.055)
    for m in (.02,.5): print("home, no other income, m",m,": price at the end of 40 years, interest above income from:",[(round(q,3) if q else None) for q in (lambda r:(r[0],r[3]))(rise(m=m,T=40,back=0,**a))])
    p0=.04/.035
    for m in (.5,2,4):
        row(f"twin m={m} no bettors, payouts spent",m=m,back=0)
        for om in (0,.03,.1,.3): row(f"   bettors .3, drain {om}",m=m,back=0,w0=.3,p0=p0,om=om)
