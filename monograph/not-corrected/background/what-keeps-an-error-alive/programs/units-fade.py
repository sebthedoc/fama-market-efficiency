"""How much error is left to come below the lasting number: area = [F0 - F(T) + (a/w) lam U(T)]/(a (n0 - n)), n0 = 1+k/w; T = end (or far away if it fades)."""
def sim(a,k,w,n,dt=5e-4,T=400):
    F=1.;U=0.;A=0.;t=0.;top=1.
    while t<T:
        e=F-U
        if e<=0 or (F<1e-7): break
        A+=e*dt; top=max(top,e); F+=(n*a*e-a*F)*dt; U+=(k*e-w*U)*dt; t+=dt
    return t,A,(1-F+a/w*U)/(a*(1+k/w-n)),1/(a*(1+k/w-n)),top
print('a k w n: end or 400 | area | formula | 1/(a(n0-n)) | top')
for p in((.5,.3,.8,1.),(.5,.3,.8,1.3),(.5,.3,.3,1.),(.5,.3,.1,1.),(.5,.3,.1,2.5),(.1,.05,.02,1.)): print(p,' '.join('%.2f'%v for v in sim(*p)))
