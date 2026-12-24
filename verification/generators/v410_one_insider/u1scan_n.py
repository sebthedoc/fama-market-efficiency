import numpy as np
rng=np.random.default_rng(1)
n=4000000
for N in [1,2,3,4,5,6,8,10,13,14,20,50]:
    eta=rng.random(n); r=(1-eta)*rng.random(n)
    if N>1: eta[:n//2]=eta[:n//2]**3
    y=N*eta/(1+N*eta);ph=1-y;th=1-y*(N-1)/N;r=np.minimum(r,1-eta);psi=1-eta-r
    D0=eta+r+.5*(psi-r)*(1-2*y)
    kap=y+(N-1)*y*ph/(N*th)
    # (1-r)dlnA = -n[(1-r)kap+r] - l(1-2r)
    J=(1-r)*kap+r+.5*(1-2*y)*(1-2*r)
    Eh=psi*J/(D0*(1-r))
    # G=1,h=0
    n1=-.5*(psi-r)/D0; l=.5*((1-2*y)*n1+1)
    Eg=(-n1*((1-r)*kap+r)-l*(1-2*r))/(1-r)
    gg=1-y*n1
    print(N,'D0',D0.min(),'J',J.min(),'Eh max',Eh.max(),'E_gamma max',Eg.max(),'dlng min',gg.min())
