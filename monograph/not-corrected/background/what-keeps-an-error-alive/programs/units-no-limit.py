# y:prop:prompt without a bound: n0=4, boom need 2.79; people unlimited, prompt units, nobody follows or corrects
def run(n,Fm,T=400):
    a,k,w=.5,.3,.1;b=n*a;F,V=1.,0.;A=0;h=.002;o=[]
    for i in range(1,int(T/h)+1):
        e=max(0,F-V);A+=e*h
        F,V=F+h*(-a*F+b*e*(1-F/Fm)),V+h*(k*e-w*V)
        if F>1e200:break
        if i%int(100/h)==0:o.append((round(i*h),round(A,3)))
    return round(i*h,1),o
for n in(2.6,3.,3.6):print(n,'no limit',run(n,1e300),'limit 100',run(n,100.))
