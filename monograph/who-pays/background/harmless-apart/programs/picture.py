"""The picture: one push, three markets. Time in stays of a believer (a = w = 1), delay 5, first push 0.2 of the largest one."""
def run(n,k,L=5.,T=60.,dt=.01,F=.2):
    N=round(L/dt);E=[];V=0.
    for i in range(int(T/dt)+1):
        e=F-V;E.append(e);ed=E[i-N] if i>=N else 0.
        f=-F+n*e*(1-F*F);g=k*ed-V
        F2,V2=F+dt*f,V+dt*g;e2=F2-V2;ed2=E[i+1-N] if i+1>=N else 0.
        F+=dt*(f-F2+n*e2*(1-F2*F2))/2;V+=dt*(g+k*ed2-V2)/2
    return E[::50]
for name,n,k in(('belief alone, n .9',.9,0.),('late supply alone, k/w .5',0.,.5),('both',.9,.5)):
    print(name);print(''.join('(%g,%.3f)'%(i*.5,x) for i,x in enumerate(run(n,k))))
