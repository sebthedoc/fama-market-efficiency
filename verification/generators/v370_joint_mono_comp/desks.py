"""Competitive research: proprietary desks (closed marginal values) and open desks."""
import math, json
import numpy as np
from scipy.optimize import brentq
from jbs_core import Econ
from marginal import parts, mc

GRID = [(sig, k, chi) for sig in (0.5, 1.0, 2.0) for k in (0.02, 0.1, 0.3) for chi in (0.005, 0.02, 0.08)]


def econ(sig, k, chi):
    return Econ(a=.25, Sig=1, sig=sig, D=.1, nu=.5, chi=chi, k=k, f=.01)


def existence_scan(Nmax=40, ns=400):
    """For N>=2 look for any s with G+ <= chi|rho'| <= L-.  G+,L- are linear in sig, chi|rho'| in chi."""
    worst = {}
    hits = []
    for k in (0.02, 0.1, 0.3):
        E = econ(1.0, k, 0.02)
        smax = E.V0 - 2 * k
        ss = np.concatenate([np.linspace(0.01, smax * 0.999, ns)])
        for N in range(2, Nmax + 1):
            for s in ss:
                r = parts(E, s, N)
                if not r:
                    continue
                e, K, Gp, Lm, _ = r
                if Gp > Lm:
                    continue
                unit = mc(E, s) / E.chi          # |rho'(s)|
                for sig, kk, chi in GRID:
                    if kk == k and sig * Gp <= chi * unit <= sig * Lm:
                        hits.append((sig, k, chi, N, float(s)))
    return hits


if __name__ == '__main__':
    print('existence hits', existence_scan(Nmax=20, ns=160)[:20])
