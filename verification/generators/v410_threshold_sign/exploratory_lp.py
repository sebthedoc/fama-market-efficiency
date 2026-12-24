# Exploratory only: discretised, truncated linear programme over one-time identities. Not a certificate; not used in the text.
import numpy as np, scipy.sparse as sp, sys
from scipy.optimize import linprog
# units Sigma=sz=1,a=1/2 (V0=1), kappa=2 sqrt(theta)
def lp(th,M,L,sgn=1,E=6.,ne=121,cs=None,qs=None):
    a=.5;k=2*np.sqrt(th); e=np.linspace(-E,E,ne);d=e[1]-e[0]
    ph=M*np.sign(e)*np.maximum(abs(e)-L,0);psi=e*ph-k*abs(ph)
    rows=[];cost=[];A=[];
    cs=np.linspace(0,2.0,21) if cs is None else cs
    qs=np.linspace(0,1.0,9) if qs is None else qs
    cols=[];n=0;blocks=[];cst=[];loc=[]
    for c in cs:
        for q in qs:
            D=.5*(1+c*c);b=-(a*e+c*(ph-q))
            # generator matrix (ne x ne) acting on w: central diff w/ upwind where needed
            up=D/d**2+np.maximum(b,0)/d;dn=D/d**2+np.maximum(-b,0)/d
            cen=(D/d**2>abs(b)/(2*d)); up=np.where(cen,D/d**2+b/(2*d),up);dn=np.where(cen,D/d**2-b/(2*d),dn)
            up=up.copy();dn=dn.copy();up[-1]=0;dn[0]=0
            # columns j=e state; rows i=w index; symmetrize over e->-e : fold rows
            G=sp.diags([-(up+dn),up[:-1],dn[1:]],[0,-1,1],format='csr') # G[i,j]= rate j->i
            F=G[(ne-1)//2:]  +0
            G2=G.tolil();G2=(G+G[::-1])[:(ne+1)//2]
            blocks.append(G2);cst.append(psi);loc.append(sp.csr_matrix(np.vstack([(e*ph-c),(ph-q),e])))
    A=sp.vstack([sp.hstack(blocks),sp.block_diag(loc),sp.csr_matrix(np.ones((1,ne*len(blocks))))]).tocsr()
    rhs=np.zeros(A.shape[0]);rhs[-1]=1
    r=linprog(sgn*np.concatenate(cst),A_eq=A,b_eq=rhs,method='highs')
    return r.fun*sgn if r.status==0 else r.message
Fc=lambda th:max(0,1-(4*th/3)**(1/3))**1.5
if __name__=='__main__':
    for th in (.7,.6,.5,.4,.25):
        k=2*np.sqrt(th);best=(-1,)
        for M in (.5,1,2,4):
            for L in (k,k+.2):
                v=lp(th,M,L)
                if not isinstance(v,str): best=max(best,(v,M,L))
        v=lp(th,best[1],best[2],-1)
        print(th,Fc(th),best,'max',v,flush=True)
