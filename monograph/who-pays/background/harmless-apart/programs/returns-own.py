# Own check, own stepping (Heun, history by index): push at the start of each round, no pool. a=1.
def rounds(n,k,w,L,dt,R=9):
    m=int(round(L/dt)); q=[0.]*(m+1); F=1.; U=1.; j=0; on=True; st=[1.]; tm=[0.]
    j=0; began=False
    while len(st)<R and j*dt<400:
        e=max(0.,F-U); q[j%(m+1)]=e
        d0=q[(j-m)%(m+1)] if j>=m else 0.; d1=q[(j-m+1)%(m+1)] if j+1>=m+1 else 0.
        f1=-F+n*e; g1=k*d0-w*U; F1=F+dt*f1; U1=U+dt*g1; e1=max(0.,F1-U1)
        f2=-F1+n*e1; g2=k*d1-w*U1
        F+=dt*(f1+f2)/2; U+=dt*(g1+g2)/2; j+=1
        if on and F<=U and j*dt>L/2: on=False
        elif not on and F>U: on=True; st.append(F); tm.append(j*dt)
    return [round(st[i+1]/st[i],4) for i in range(len(st)-1)], round(tm[-1]-tm[-2],3) if len(tm)>1 else None
for (k,w,L,nr) in [(10,5,.5,2.583),(10,5,1.,2.296),(10,5,.3,2.843),(4,5,3.,None)]:
    for n in ([nr*.98,nr*1.02] if nr else [1.7,1.78]):
        for dt in (.002,.001):
            r,T=rounds(n,k,w,L,dt); print('k',k,'w',w,'L',L,'n %.3f'%n,'dt',dt,'factor late',r[-1:],'round',T)
print('a above w (k 10, w .8, L 1, n 2.5):',rounds(2.5,10,.8,1.,.002))
