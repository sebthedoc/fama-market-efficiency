"""Section 1: size and length of the boom without correctors, and when a small held error has added up to as much.
F' = a n e (1 - F/v) - a F, V' = k e - w V, e = max(F - V, 0)."""
a,k,w,v,n=.5,.3,.1,20.,6
for h in (1e-3,5e-4):
    F,V,t,A,top,end=1.,0.,0.,0.,0.,None; marks=[]
    while t<60:
        e=max(F-V,0.); top=max(top,e); A+=e*h
        F,V=F+h*(a*n*e*(1-F/v)-a*F),V+h*(k*e-w*V); t+=h
        if end is None and F-V<=0: end=t
    print('step',h,'top %.2f'%top,'over after %.2f years'%end,'area %.2f'%A)
    # held at c: the error climbs from its start 1 or falls to c at once; about c a year
    print('   held at c the sum passes the area after', {c:round(A/c,1) for c in (.1,.5,1)})
