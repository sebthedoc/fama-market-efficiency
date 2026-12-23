"""Closed forms for the marginal private value of precision at a symmetric desk profile."""
import math
from jbs_core import Econ


def parts(E,s,N):
    e=E.eq(s,N)
    if e is None: return None
    a2=E.al2; Pm=a2*s+E.Q; K=1-s/Pm
    A=e['A']; z0=e['bi']; lam=e['lam']; c=E.c1; phi=e['phi']; th=e['th']; tau=e['tau']
    B=(z0/2+c*K*A*phi)/(1-c*(1-K)*phi)
    Ne=0.5-c*lam*(K*A+(1-K)*B)
    ups=lam+tau-c*lam*lam*A
    Gp=Ne*Ne/ups/E.D
    Lm=(1-c*th*th)*A/E.D
    drho=-(E.rho(s*(1+1e-6))-E.rho(s*(1-1e-6)))/(2e-6*s)
    return e,K,Gp,Lm,E.chi*drho


def mc(E,s):
    io=E.iota(s); P=E.al2*s+E.Q
    return E.chi*E.rho(s)*((1-E.al2)/io+1/s+E.al2/P)
