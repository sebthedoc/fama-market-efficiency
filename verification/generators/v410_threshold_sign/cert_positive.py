"""Interval certificate for the positive side.
Units Sigma = sigma_z = 1, a = 1/2 (V0 = 1), kappa = 2 sqrt(theta).  For the rule M sign(e)(|e|-kappa)_+ the module
proves  Pi_t >= B(theta) = M G - 2 M (2 Q P + sqrt(G - 4 Q^2) sqrt(P)),  P = 1 - (sqrt(1/4+M^2) - 1/2)/M^2,
Q = P(g > kappa), G = E(|g| - kappa)_+^2.  Here B > F_c(k/3) = (1 - (4 theta/3)^{1/3})^{3/2} is checked on
[THETA1, 3/4] with outward-rounded arithmetic (mpmath.iv, 100 bits)."""
import sys
from mpmath import iv, mp
iv.prec = 100; mp.prec = 100
MM = iv.mpf(9) / 200
half = iv.mpf(1) / 2

def pdf(x): return iv.exp(-x * x / 2) / iv.sqrt(2 * iv.pi)

def Q_point(x):
    """Upper normal tail at a thin interval x in (0,2]: alternating series, first omitted term as error."""
    t = x; s = iv.mpf(0); n = 0; y = x * x / 2; fact = iv.mpf(1)   # term_n = (-1)^n x (x^2/2)^n /(n!(2n+1))
    pw = x
    while True:
        term = pw / (fact * (2 * n + 1))
        if n > 4 and term.b < mp.mpf(2) ** -90: break              # terms decrease for n > 2 since y <= 2
        s += term if n % 2 == 0 else -term
        n += 1; pw = pw * y; fact = fact * n
    err = iv.mpf([-term.b, term.b])
    return half - (s + err) / iv.sqrt(2 * iv.pi)

def tail(k):
    """Q and G on an interval k: both decrease in k."""
    lo, hi = iv.mpf(k.a), iv.mpf(k.b)
    Q = iv.mpf([Q_point(hi).a, Q_point(lo).b])
    g = lambda x: 2 * ((1 + x * x) * Q_point(x) - x * pdf(x))
    return Q, iv.mpf([g(hi).a, g(lo).b])

def B(th):
    k = 2 * iv.sqrt(th); Q, G = tail(k)
    P = 1 - (iv.sqrt(iv.mpf(1) / 4 + MM * MM) - half) / (MM * MM)
    return MM * G - 2 * MM * (2 * Q * P + iv.sqrt(G - 4 * Q * Q) * iv.sqrt(P))

def Fc(th):
    """decreasing in theta; upper bound from the left end point"""
    x = 1 - iv.exp(iv.log(4 * iv.mpf(th.a) / 3) / 3)
    x = iv.mpf([max(x.a, mp.mpf(0)), max(x.b, mp.mpf(0))])
    return iv.sqrt(x) ** 3

def certify(t0, t1, N):
    worst = None
    for i in range(N):
        a = iv.mpf(t0) + (iv.mpf(t1) - t0) * i / N; b = iv.mpf(t0) + (iv.mpf(t1) - t0) * (i + 1) / N
        th = iv.mpf([a.a, b.b]); m = B(th).a - Fc(th).b
        worst = m if worst is None else min(worst, m)
        if not m > 0: return False, i, m
    return True, N, worst

if __name__ == '__main__':
    q = Q_point(iv.mpf(1)); print('Q(1) =', q)
    for t in (iv.mpf(147) / 200, iv.mpf(37) / 50, iv.mpf(3) / 4):
        print('theta', mp.nstr(t.mid, 8), 'B in', mp.nstr(B(t).a, 10), mp.nstr(B(t).b, 10), 'F_c <=', mp.nstr(Fc(t).b, 10))
    t0 = iv.mpf(147) / 200
    ok, n, w = certify(t0, iv.mpf(3) / 4, 400)
    print('CERTIFIED' if ok else 'FAILED', 'B > F_c(k/3) on [0.735, 0.75], boxes', n, 'least margin', mp.nstr(w, 6))
    sys.exit(0 if ok else 1)
