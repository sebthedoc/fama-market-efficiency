from gap import *
def dens(s,eg):   # weight e^2 dP on grid of sizes, and rate as function of size
    z=s['z']; r=np.where(z>0,s['mu']/np.maximum(s['E'],1e-12),1.); w=s['E']**2*np.exp(-z*z/2)
    W=np.concatenate([[0],np.cumsum((w[1:]+w[:-1])/2)]); W/=W[-1]
    return np.interp(eg,s['E'],W,right=1.),np.interp(.5*(eg[1:]+eg[:-1]),s['E'],r,right=r[-1])
print('one market: change of regression rate split into change of rate at given size, and change of mix')
for sw,k in((.5,.5),(1,.5),(1,1),(2,1)):
  S={a:solve(1/sw,k,a) for a in(.01,.1,.3,1,3,1e9)}; L=list(S)
  for a,b in zip(L[:-1],L[1:]):
    eg=np.linspace(0,9,60001); Wa,ra=dens(S[a],eg); Wb,rb=dens(S[b],eg); da,db=np.diff(Wa),np.diff(Wb)
    print(sw,k,a,'->',b,'total %.4f'%(beta(S[b])-beta(S[a])),'at given size %.4f'%np.sum((rb-ra)*(da+db)/2),'mix %.4f'%np.sum((ra+rb)/2*(db-da)))
print('regression on gaps whose mistake is above z0 only (slope of expected change on size, through 0)')
for sw,k in((.5,.5),(1,.5),(1,1),(2,1)):
  for a in(.01,.3,1,3,1e9):
    s=solve(1/sw,k,a); w=np.exp(-s['z']**2/2)
    print(sw,k,a,[round(float(np.sum((s['mu']*s['E']*w)[s['z']>=c])/np.sum((s['E']**2*w)[s['z']>=c])),3) for c in(0,1,1.5,2)])
print('two kinds pooled, nu=.2 and 1, same s, w=s, no bill: K, c1,c2, pooled rate, half-life years; each kind keeps its own rate')
for K in(1e-6,.3,1,3,10,1e4):
  c=np.array([cinf(n*K,1.) for n in(.2,1.)]); n=np.array([.2,1.]); W=c**2/n; b=(n*W).sum()/W.sum(); print(K,c.round(4),round(b,4),round(np.log(2)/b,2))
print('J(c)=c/(1-c)+m^2/(m^2+c^2) increasing? smallest slope'); c=np.linspace(1e-4,.999,20000)
for m in(1.,.65,.5,.4,.3): print(m,np.min(1/(1-c)**2-2*c*m*m/(m*m+c*c)**2))
print('simulation: s=w,k=.5')
rng=np.random.default_rng(1)
for a in(.1,1,1e9):
  s=solve(1,.5,a); f=lambda y:np.sign(y)*np.interp(abs(y),s['z'],s['E'])
  dt=.002; z=rng.standard_normal(4_000_000); e=f(z)
  y=z*np.exp(-dt)+np.sqrt(1-np.exp(-2*dt))*rng.standard_normal(z.size); e1=f(y); sl=[]
  b=-np.log((e*e1).sum()/(e*e).sum())/dt; se=np.std(e*(e1-e))/np.sqrt(z.size)/np.mean(e*e)/dt
  y=z*np.exp(-1)+np.sqrt(1-np.exp(-2))*rng.standard_normal(z.size); b1=-np.log((e*f(y)).sum()/(e*e).sum())
  # first passage from z0=3
  z1=inv(s,np.interp(3,s['z'],s['E'])/2); n=40000; y=np.full(n,3.); t=np.zeros(n); live=np.ones(n,bool); d=.001
  while live.any():
    i=np.where(live)[0]; o=y[i]; y[i]=o*np.exp(-d)+np.sqrt(1-np.exp(-2*d))*rng.standard_normal(i.size); t[i]+=d
    hit=(y[i]<=z1)|(rng.random(i.size)<np.exp(-np.maximum(o-z1,0)*np.maximum(y[i]-z1,0)/d)); live[i[hit]]=False
  print('a %g'%a,'regression rate short lag %.4f +- %.4f, theory %.4f; lag 1/nu: %.4f'%(b,se,beta(s),b1),'| time to half from 3: %.4f +- %.4f, theory %.4f'%(t.mean(),t.std()/n**.5,half(s,3)))
