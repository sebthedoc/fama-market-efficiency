#!/usr/bin/env python3
"""Upper bound of the one-shot bracket at k=0.05 (kappa^2=0.1).

J <= (1/2)(sqrt(D(1-D)) - kappa E|X|), D = mmse(X from Y=X+Z).
For lam>0: sqrt(D(1-D)) <= g(lam) + lam D, g(lam)=(sqrt(1+lam^2)-lam)/2.
For any estimator h: D <= E psi(X), psi(x)=E(h(x+Z)-x)^2. Hence
2J <= g(lam) + sup_x {lam psi(x) - kappa|x|}.
Here h(y)=sign(y)(|y|-T)_+, T=1.236, lam=0.351. psi is even, psi'(x)=2x P(|x+Z|<T).
So psi increases on x>=0; psi' <= 2x makes the bracket decrease on [0,kappa/(2 lam)];
psi <= 1+T^2 makes it nonpositive for x >= lam(1+T^2)/kappa. Between: cells [x_j,x_{j+1}],
bracket <= lam psi(x_{j+1}) - kappa x_j. All tests raise; none is an assert statement."""
import mpmath as mp
from mpmath import iv
mp.mp.dps = 40; iv.dps = 30
hi = lambda x: mp.mpf(x._mpi_[1]); lo = lambda x: mp.mpf(x._mpi_[0])
def erf_iv(x):
    # exp(-x^2) * positive series; tail after a term t with ratio <= 1/2 is <= |t|
    s = t = x; x2 = 2*x*x; n = 0
    while True:
        n += 1; t = t*x2/(2*n + 1); s = s + t
        m = max(abs(lo(t)), abs(hi(t)))
        if hi(x2)/(2*n + 3) < 0.5 and m < mp.mpf(10)**-25: break
    return 2/iv.sqrt(iv.pi)*iv.exp(-x*x)*(s + iv.mpf([-m, m]))
S2 = iv.sqrt(iv.mpf(2)); S2P = iv.sqrt(2*iv.pi)
Phi = lambda u: (1 + erf_iv(u/S2))/2
phi = lambda u: iv.exp(-u*u/2)/S2P
def psi(x, T):
    a, b = T - x, -T - x; Fa, Fb = Phi(a), Phi(b)
    return x*x*(Fa - Fb) + (1 + T*T)*(1 - Fa + Fb) + (a - 2*T)*phi(a) - (b + 2*T)*phi(b)
def main(N=4000):
    T, lam, kap = iv.mpf('1.236'), iv.mpf('0.351'), iv.sqrt(iv.mpf(1)/10)
    g = (iv.sqrt(1 + lam*lam) - lam)/2
    x0, X = lo(kap/(2*lam)), hi(lam*(1 + T*T)/kap)
    best = max(mp.mpf(0), hi(lam*psi(iv.mpf(0), T))); prev = x0
    for j in range(1, N + 1):
        nx = X if j == N else x0 + (X - x0)*j/N
        if not nx > prev: raise SystemExit('cells do not cover')
        best = max(best, hi(lam*psi(iv.mpf(nx), T) - kap*iv.mpf(prev))); prev = nx
    J = hi((g + iv.mpf(best))/2)
    print('cells', N, 'sup J <=', mp.nstr(J, 14))
    if not J <= lo(iv.mpf('0.19308511')): raise SystemExit('FAIL')
    print('PASS sup J <= 0.19308511')
if __name__ == '__main__': main()
