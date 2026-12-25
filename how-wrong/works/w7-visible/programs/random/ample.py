from gap import *
print('ample wealth. s/w,k: edge z*, deterministic edge k m, jump of yearly fall at edge (just inside/just outside), fall/(h) at z=2,3,5 , beta, half2, half3 (uncorrected ln2 path: T), share present')
for sw in(.25,.5,1,2):
  for k in(.25,.5,1,1.5,2):
    s=solve(1/sw,k,1e9); e=edge(s); h=k/sw
    print(sw,k,round(e,3),round(h,3),round(k*np.sqrt(1/sw**2+1)/max(e,1e-9),2) if e>.02 else 'always in',[round(float(np.interp(z,s['z'],s['mu'])/h),3) for z in(2,3,5)],'beta %.4f'%beta(s),'rate at 1,2,3',[round(float(rate(s,z)),2) for z in(1,2,3)],'half',[round(half(s,z),2) for z in(1,2,3)],'plain',[round(T(z,z/2),2) for z in(1,2,3)])
z=np.linspace(0,12,60001); I=np.concatenate([[0],np.cumsum((M(z)[1:]+M(z)[:-1])/2)*(z[1]-z[0])])
print('beta, small bill limit',mean(z,M(z)**2)/mean(z,I**2))
print('small w (m=.05,.01): beta'); 
from scipy.integrate import solve_ivp
for m in(.05,.01,.001):
  for k in(.5,1,2,3):
    sol=solve_ivp(lambda z,q:[z*np.tanh(q[0])-k],(12,0),[np.arctanh(k/12)],rtol=1e-10,atol=1e-12,dense_output=True)
    q=sol.sol(z)[0]; v=np.minimum(1,m*np.sinh(np.minimum(q,700))); E=np.concatenate([[0],np.cumsum((v[1:]+v[:-1])/2)*(z[1]-z[0])])
    print(m,k,round(mean(z,v**2)/mean(z,E**2),3))
