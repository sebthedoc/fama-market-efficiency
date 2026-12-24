"""Checks for the parts of module np added after the first version: Lemma np:lem:batch, np:rem:N,
Proposition np:prop:conv (algebra), Lemma np:lem:gamma (paths with a = 0). Not part of the proofs."""
import sympy as sp, numpy as np, sys
from rtu_core import fwd
fails=0
def check(n,ok,i=''):
    global fails; fails+=(not ok); print(('PASS ' if ok else 'FAIL ')+n,i)
Z=lambda q: sp.simplify(sp.together(q))==0
eta,r,N,n,l,G,h=sp.symbols('eta r N n l G h')
def batch(N):
    y=N*eta/(1+N*eta); psi=1-eta-r; D=eta+r+(psi-r)*(1-2*y)/2
    return y,psi,D
y,psi,D=batch(1)
# differentials: d ln A = -y n - r/(1-r)(n-l) - l ; l = ((1-2y)n+G)/2 ; n D + (psi-r)G/2 + psi h = 0
nn=lambda G,h: -(psi*h+(psi-r)*G/2)/D
ll=lambda G,h: ((1-2*y)*nn(G,h)+G)/2
dA=lambda G,h: -y*nn(G,h)-r/(1-r)*(nn(G,h)-ll(G,h))-ll(G,h)
EA,EG=dA(0,1),dA(1,0)
check('E_A',Z(EA-psi*(sp.Rational(1,2)+y*r)/(D*(1-r))))
check('E_gamma',Z(EG-(-2*eta*y+r*(2*eta-4*y)+2*y*r**2)/(2*D*(1-r))))
check('dlng/dlnA',Z(-y*nn(0,1)-y*psi/D)); check('dlng/dlngamma',Z(1-y*nn(1,0)-1-y*(psi-r)/(2*D)))
num=-2*eta*y+r*(2*eta-4*y)+2*y*r**2
check('E_gamma numerator at r=1-eta',Z(num.subs(r,1-eta)+2*eta**2*(1-y)))
q=2*y*eta+r*(2*y-eta/2)-y*r**2
check('D(1-r)(1-E_A)',Z(D*(1-r)*(1-EA)-q))
check('its value at r=1-eta',Z(q.subs(r,1-eta)-eta*(sp.Rational(1,2)+2*eta-eta**2/2)/(1+eta)))
yN,pN,DN=batch(N)
check('2(1+N eta)D',Z(2*(1+N*eta)*DN-(1-(N-1)*eta+3*N*eta**2+4*N*eta*r)))
check('discriminant',sp.expand((N-1)**2-12*N-(N**2-14*N+1))==0)
th,z,la,ta,c1,A=sp.symbols('theta z lambda tau c1 A')
pol=sp.Poly(sp.expand(th*(z+h)-(la+ta)*(z+h)**2+c1*A*(th-la*(z+h))**2),h); up=la+ta-c1*la**2*A
check('one-date deviation',Z(pol.coeff_monomial(h**2)+up) and Z(pol.coeff_monomial(h)-(th*(1-2*c1*la*A)-2*up*z)))
# a = 0, iota = 1: forward shooting from a large gap; bounded gap, K_t<=1
def path(P,g0,T=90,block=5):
    def side(y1,g):
        for _ in range(900):
            s=fwd(P,g,y1)
            if s is None: return 1
            g,y1=s
            if y1<1e-9: return -1
        return -1
    out=[];g=g0;NN=P[0]
    while len(out)<T:
        lo,hi=1e-12,NN/(NN+1.)*(1-1e-12)
        for _ in range(55):
            m=.5*(lo+hi)
            if side(m,g)>0: hi=m
            else: lo=m
        yy=.5*(lo+hi)
        for _ in range(block):
            out.append((g,yy)); s=fwd(P,g,yy)
            if s is None: return out
            g,yy=s
    return out
for P in [(1,1.,.8,.05),(2,1.,.8,.05),(3,1.,.7,2.),(1,1.,.7,20.)]:
    p=path(P,2e3); gs=[a for a,_ in p]; ys=[b for _,b in p]
    from rtu_core import step_data
    K=max(step_data(P,p[i],p[i+1])['K'] for i in range(len(p)-1))
    check('a=0 path N=%d q=%.1f chi=%.2f'%(P[0],P[2],P[3]),len(p)>=90 and max(gs)<=2000.01 and K<=1,'gamma: %.0f -> %.4f, y -> %.4f, max K = %.6f'%(gs[0],gs[-1],ys[-1],K))
print('failures:',fails); sys.exit(fails>0)
