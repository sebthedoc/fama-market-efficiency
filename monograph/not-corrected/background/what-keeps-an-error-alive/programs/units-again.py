# Own check of two findings of another session. (1) Late building: an error below 1+k/w that ends and comes back.
# F'=-aF+be(1-F/Fm), U'=k e(t-L)-wU, e=max(0,F-U). (2) stable rest: n > n0^2 (1-w/a).
def run(a,k,w,n,L,T,dt,Fm=20.,F=1.,U=0.):
    m=int(round(L/dt)); q=[0.]*(m+1); i=0; ends=0; on=True; area=0.; late=0.
    for j in range(int(T/dt)):
        e=max(0.,F-U)
        if e<=0 and on: ends+=1; on=False
        elif e>0: on=True
        q[i]=e; old=q[(i+1)%(m+1)] if m else e; i=(i+1)%(m+1)
        F+=dt*(-a*F+n*a*e*(1-F/Fm)); U+=dt*(k*old-w*U)
        area+=e*dt
        if j*dt>T/2: late+=e*dt
    return ends,round(area,2),round(late/(T/2),4)
print('late building, pool 20, 600 years: times ended, area, mean error in second half')
for a,k,w,n,L in [(.1,1,.5,2.85,5),(.1,1,.5,2.85,1),(.1,1,.5,2.85,0),(.1,1,.5,2.0,5),(.1,1,.5,1.3,5),(.5,1,.1,2.85,5),(.5,1,.1,8,5),(.5,1,.5,2.85,5)]:
    print((a,k,w,n,L),'n0',round(1+k/w,2),run(a,k,w,n,L,600,.01))
print('step halved',run(.1,1,.5,2.85,5,600,.005))
print('rest: push of 1 per cent from the resting state, end count and mean error late against e*')
a,k,w=.5,.3,.1; n0=1+k/w
for f in (.95,1.05):
    n=f*n0**2*(1-w/a); Fs=20*(1-n0/n); es=Fs/n0
    print(round(n,2),run(a,k,w,n,0,400,.005,20.,Fs*1.01,k/w*es),round(es,3))
