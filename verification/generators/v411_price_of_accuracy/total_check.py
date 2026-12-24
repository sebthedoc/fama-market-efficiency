# (1) coin redrawn each unit of time, sigma=1: linear centred order, energy vs 2 ln2, average error vs beta.
# (2) question protocol with orders 0 or +M: energy against 31 h(p), final error. (3) Gaussian value redrawn: log growth. floating point
import numpy as np
r=np.random.default_rng(6);ln=np.log
print('coin, order beta(g-p): beta, energy per date, 2 ln2=%.4f, average error, bound 2 ln2/beta^2'%(2*ln(2)))
for be in (2,4,8,16):
    # log-odds L under g=+1 in own clock s=beta^2 t: dL=2 ds+2 dB ; m=tanh L ; error 1-m^2 in mean
    N=20000;S=min(be*be,40.);n=int(S/.005);d=S/n;L=np.zeros(N);acc=0.
    for i in range(n):
        acc+=np.mean(1-np.tanh(L)**2)*d; L+=2*(1-0)*d/2*1+np.sqrt(d)*r.normal(size=N)   # L=atanh(m): dL=g ds+dB
    print('  %4d  %.4f   %.6f  %.6f'%(be,acc,acc/be**2,2*ln(2)/be**2))
print('questions: p, J, energy (sim), 31 h(p), 2 h(p), final error (sim), bound p e^-J')
for p in (.5,.2,.03,.003):
    N=1000000;b=r.random(N)<p;g=np.zeros(N,bool);E=0;J=5
    for j in range(1,J+1):
        A=8*(ln(1/p)+j);w=(g!=b);E+=A*w.mean();z=w*np.sqrt(A)+r.normal(size=N);g^=(z>np.sqrt(A)/2)
    h=-p*ln(p)-(1-p)*ln(1-p);print('  %.3f %d  %.4f  %.4f  %.4f  %.1e  %.1e'%(p,J,E,31*h,2*h,(g!=b).mean(),p*np.exp(-J)))
print('largest exact energy bound / h(p):',max(8*p*((ln(1/p)+1)+sum(.5*np.exp(-(j-1))*(ln(1/p)+j) for j in range(2,60)))/(-p*ln(p)-(1-p)*ln(1-p)) for p in np.geomspace(1e-9,.5,4000)))
print('Gaussian redraw: rho, avg error v, info per date, ratio to (1/2)ln(1/v)')
for rho in (1e2,1e4,1e8,1e16,1e32): v=ln(1+rho)/rho;i=.5*ln(1+rho);print('  %.0e %.2e %.3f %.3f'%(rho,v,i,i/(.5*ln(1/v))))
