"""Sanity only (no proof): no bill and bill; checks u_K>=0, (u/K)_K<=0, concavity, S. implicit diffusion, x=ln K."""
import numpy as np
from scipy.linalg import solve_banded
def run(h,Phi,n=801,dt=5e-4):
    x=np.linspace(-9,9,n);dx=x[1]-x[0];k=np.exp(x);t=np.log(h if h else 1e-2);u=np.exp(t)*k/(1+k) if not h else 1e-9*k/(1+k);out=[]
    marks=[1.5*h,3*h,6*h,12*h] if h else [1,3,6,12]; marks=[m for m in marks if m<=Phi]
    while marks:
        ph=np.exp(t);ux=np.gradient(u,dx);S=1/(1-u*ux/k);L=S*u/k;D=.5*(S*u/k)**2;m=np.minimum(1,L/h) if h else 1.
        A=dt/dx**2*D;C=dt*(D+h*h/2*m)/(2*dx);sh=(L>h) 
        B=np.zeros((3,n));B[1]=1+2*A+dt*np.where(sh,S/k,0);B[0,1:]=(-A+C)[:-1];B[2,:-1]=(-A-C)[1:];rhs=u+dt*(ph-np.where(sh,0,h))
        B[0,1]=-0.;B[1,0]=1;rhs[0]=u[0]+0;B[1,0]=1+dt*S[0]/k[0]*sh[0];rhs[0]=u[0]+dt*(ph-(0 if sh[0] else h));B[2,-2]=-1;B[1,-1]=1;rhs[-1]=0
        u=solve_banded((1,1),B,rhs);t+=dt
        if np.exp(t)>=marks[0]:
            I=slice(40,-40);ux=np.gradient(u,dx);kk=(np.gradient(ux,dx)-ux)
            print("h",h,"phi %.2f x %s: min u_K*K/u %.1e, max %.4f, max K^2u_KK/u %.1e, max S %.2f"%(marks[0],h and round(marks[0]/h,1),(ux/u)[I].min(),(ux/u)[I].max(),(kk/u)[I].max(),(1/(1-u*ux/k)).max()));marks.pop(0)
run(0,12);run(.316,4);run(1.5,18)
