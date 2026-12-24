"""Exact test: linearised tilt k=z/(2L), xhat=1, lambda1=0, common shift moving at speed -1. Exact: k constant, no dQ-part anywhere."""
import sys,numpy as np; import lin,sine
r,vk=1.,.5
for n in (10,20,40):
    L,q,A,N,B,M,zeta,J,pL,pm=lin.mats(n,r,vk); x,w=np.polynomial.legendre.leggauss(400); z=L*x; w=L*w; j=np.arange(1,n+1)
    a=(np.cos(np.outer(j,np.pi*(z+L)/2/L))/L**.5*w)@(z/2/L); s=np.r_[a,-(a@zeta[:n]),0]; dr=(A@s+B@np.r_[-1.,0])[:n]; no=(N@s)[:n]
    print("cosine n %d: drift error %.1e, dQ error in k: norm %.4f, lowest even mode %.4f"%(n,abs(dr).max(),np.linalg.norm(no),no[1]),end=" | ")
    L,q,A,B,N,D,M,Z,o,c,K=sine.setup(n,r,vk); a=(np.sin(np.outer(j,np.pi*(z+L)/2/L))/L**.5*w)@(z/2/L); s=np.r_[a,0]; u=np.r_[0,1.]
    dr=A@s+B@u; no=N@s+D@u; dc=c@dr; print("sine: drift error %.1e, speed of shift %.4f (-1), dQ-part of the shift %.1e, of the half-width %.4f; dQ error norm in H^-1 %.4f"%(abs(dr[:n]).max(),dc,abs(c@no),o@no,np.linalg.norm(no[:n]/(j*np.pi/2/L))))
