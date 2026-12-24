"""Floating-point constants for NOTE_FOR_F1.md. Units: V0 = 1, Sigma = 2a, 2aH = 1/u^2, v0 = V0."""
import numpy as np
from scipy.optimize import brentq
C = 131                                   # constant of the explicit rate theorem (general profiles)
for u in (.25, .1, .01, 1e-4):
    k = np.pi*u**3/4; ks = k/(16*u*u)     # charge raised by s = 1/(4u)
    def need(y):
        L = max(np.log(np.e+1/y), 6.5)
        return C*y*L + u*u*np.sqrt(ks*(1+ks)/(16*L)) - .5
    y = brentq(need, 1e-9, 1)
    print(f"u={u} k/V0={k:.3e} 4a s^2 k<=Sigma: {2*ks <= 1}  V/(k V0^2)^(1/3) between {y*ks/k**(1/3):.3e} and {3*u/k**(1/3):.4f}")
