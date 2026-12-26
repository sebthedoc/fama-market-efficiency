# Makers also cut their usual building when the price is low (orders k*e of either sign), price free on both sides.
# F'=-aF+b e, V'=k e(t-L)-wV, e=p(F-V); a=1, b=n, r=k/w. Claim (k<w, p=1): |n-1|>=r: no swing at any delay (n<1);
# 1-r<n<1+r: swings grow once L is above L*, y=omega^2 the root of (y+(1-n)^2)(y+w^2)=k^2(1+y).
import math,cmath
def crit(n,k,w):
    B=(1-n)**2+w*w-k*k; C=(1-n)**2*w*w-k*k
    D=B*B-4*C
    if D<0: return None
    y=(-B+math.sqrt(D))/2
    if y<=0: return None
    o=math.sqrt(y); s=1j*o
    z=-(s+1-n)*(s+w)/(k*(s+1))      # exp(-s L)
    L=(-cmath.phase(z))%(2*math.pi)/o
    return o,L
def grow(n,k,w,L,dt,T):              # late over earlier swing of e, linear, Heun
    m=max(1,int(round(L/dt))); q=[0.]*m; i=0; F=1.; V=0.; A=B=0.; N=int(T/dt)
    for j in range(N):
        e=F-V; o0=q[i]; q[i]=e; i=(i+1)%m; o1=q[i] if m>1 else e
        f1=-F+n*e; g1=k*o0-w*V; F1=F+dt*f1; V1=V+dt*g1; e1=F1-V1
        F+=dt*(f1-F1+n*e1)/2; V+=dt*(g1+k*o1-w*V1)/2
        if N//3<=j<2*N//3: A=max(A,abs(e))
        elif j>=2*N//3: B=max(B,abs(e))
    return B/A
if __name__=='__main__':
    print('critical delay L* (in believers stays), period P, P/L*; swing late/earlier at 0.93 L* and 1.07 L*')
    for n,k,w in [(.5,.8,1.),(.7,.5,1.),(.9,.5,1.),(.9,.2,1.),(1.1,.5,1.),(.5,.4,.5),(.9,.1,.3),(.8,2.5,5.),(0.,1.5,1.)]:
        o,L=crit(n,k,w); P=2*math.pi/o; T=max(12*P,60); dt=L/ max(60,int(L/.01)) 
        dt=max(dt,T/120000)
        print((n,k,w),'n+k/w %.2f'%(n+k/w),'L* %.3f'%L,'P %.2f'%P,'P/L %.2f'%(P/L),['%.3f'%grow(n,k,w,f*L,dt,T) for f in(.93,1.07)])
    print('n+k/w below 1: swing late/earlier at delays 1,5,20')
    for n,k,w in [(.4,.5,1.),(.8,.15,1.),(.3,.3,.5)]:
        print((n,k,w),crit(n,k,w),['%.2e'%grow(n,k,w,L,.01,30*L+60) for L in(1.,5.,20.)])
