"""Tightness under the three research institutions on the 27-point grid. Writes results_desks.json."""
import math, json, sys
import numpy as np
from jbs_core import Econ
from desks import GRID, econ


def open_desks(sig, k, chi, Nmax=40, extra=3):
    E = econ(sig, k, chi)
    tab = []
    stop = None
    for N in range(1, Nmax + 1):
        c = econ(sig, k, N * chi).club(N)
        if c is None or c[1] <= 0:
            tab.append((N, None, 0.0, None))
        else:
            s, _, e = c
            e = E.eq(s, N)
            tab.append((N, s, (e['oper'] - chi * e['R']) / N, e))
        if tab[-1][2] < E.f:
            stop = stop or N
            if N >= stop + extra:
                break
    ok = [t for t in tab if t[2] >= E.f]
    mono = all(tab[i][2] >= tab[i + 1][2] - 1e-12 for i in range(len(tab) - 1))
    return (ok[-1] if ok else None), mono, E


def row(sig, k, chi):
    best, mono, E = open_desks(sig, k, chi)
    if best is None:
        return dict(sig=sig, k=k, chi=chi, N=0, monotone_u=mono)
    N, s, u, e = best
    F, Fb = N * E.f, N * u
    VJ, VJb = E.floor(F), E.floor(Fb)
    H = E.Hrate(VJ)
    from scipy.optimize import minimize_scalar
    sJ = minimize_scalar(lambda x: -(E.Xi(VJ - x, H) - chi * E.rho(x)), bounds=(1e-9, VJ - 2 * k),
                         method='bounded', options=dict(xatol=1e-12)).x
    V = e['V']
    return dict(sig=sig, k=k, chi=chi, N=N, s=s, g=e['g'], V=V, u=u, VJ=VJ, VJb=VJb, sJ=float(sJ), gJ=float(VJ - sJ),
                r=V / VJ, rb=V / VJb, rent_bills=e['oper'] / (F + chi * e['R']), monotone_u=mono)


if __name__ == '__main__':
    rows = [row(*p) for p in GRID]
    for r in rows:
        print(r, flush=True)
    json.dump(rows, open('results_desks.json', 'w'), indent=1)
