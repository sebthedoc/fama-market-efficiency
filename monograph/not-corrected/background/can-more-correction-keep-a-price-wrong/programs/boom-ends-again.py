"""the identity for D by differences; case n<=n0: no attracting rest point on the edge; own runs."""
import random,math
random.seed(4);worst=0
def field(s,G,c,k,g,a):return (1+s)*(k+c*s)-G*s,(g-G)*(a-G/(1+s))
for _ in range(300):
    a=1.;w=random.uniform(.05,.95);c=a-w;k=random.uniform(.05,3);g=random.uniform(.5,8);al=random.uniform(.2,3)
    s=random.uniform(.2,4);G=random.uniform(.1,.9)*g;B=lambda s,G:s**al*(1+s)**(-1-al)*(g-G)**(al-1);h=1e-5
    d=(B(s+h,G)*field(s+h,G,c,k,g,a)[0]-B(s-h,G)*field(s-h,G,c,k,g,a)[0]+B(s,G+h)*field(s,G+h,c,k,g,a)[1]-B(s,G-h)*field(s,G-h,c,k,g,a)[1])/(2*h)/B(s,G)
    worst=max(worst,abs(d-(c*(1+s)-g/(1+s)+al*(k/s-w))))
print('largest gap in the identity for D %.1e'%worst)
bad=in_range=out=0
for _ in range(400000):
    w=random.uniform(.02,.98);c=1-w;k=10**random.uniform(-2,1);n0=1+k/w;n=random.uniform(1,n0)
    q=c+k-n;disc=q*q-4*c*k
    if q>=0 or disc<0:continue
    s1=(-q-math.sqrt(disc))/(2*c);att=1-n/(1+s1)>0
    if n<=n0*n0*c: in_range+=1;bad+=att
    else: out+=att
print('n<=n0: edge has rest points and n in range',in_range,', attracting one among them',bad,'; attracting ones out of range',out)
def run(n,w,k,F,V,T=3000,dt=.002):
    t=0
    while t<T:
        e=F-V
        if e<=0:return 'ends %.0f'%t
        if e<1e-9:return 'fades'
        f=lambda F,V:(n*(F-V)*(1-F)-F,k*(F-V)-w*V)
        a=f(F,V);b=f(F+dt*a[0]/2,V+dt*a[1]/2);F+=dt*b[0];V+=dt*b[1];t+=dt
    return 'stands'
c=0;res={}
for _ in range(40):
    w=random.uniform(.05,.8);k=random.uniform(.1,2)*w;n0=1+k/w;m=n0*n0*(1-w)
    if m<1.05:continue
    n=random.uniform(1,.97*m);F=random.uniform(.05,.9);r=run(n,w,k,F,random.uniform(0,.8)*F,T=600)
    res[r.split()[0]]=res.get(r.split()[0],0)+1
print('runs in range',res);print('n<n0 but out of range: n 1.35 w .5 k .2 ->',run(1.35,.5,.2,.05,.03))
