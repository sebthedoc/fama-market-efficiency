"""Logarithmic utility in a complete two-state market: the ratio of the fee to (tau/2) E Delta^2
when the forecast increment is measured against public risk, chi2(P_S || q), and against
informed risk, chi2(q || P_S). Supports the remark on units after the theorem on logarithmic utility."""
from mpmath import mp, mpf, log, exp
mp.dps = 40

def kl(p, q):
    return sum(pi * log(pi / qi) for pi, qi in zip(p, q) if pi > 0)

def chi2(p, q):  # chi2(p || q) = sum (p - q)^2 / q
    return sum((pi - qi) ** 2 / qi for pi, qi in zip(p, q))

def ratios(q1, p1, alpha):
    """Signal: with probability alpha the posterior of state 1 is p1, otherwise (q1 - alpha p1)/(1 - alpha)."""
    q = (q1, 1 - q1)
    r1 = (q1 - alpha * p1) / (1 - alpha)
    posts = [(alpha, (p1, 1 - p1)), (1 - alpha, (r1, 1 - r1))]
    I = sum(w * kl(P, q) for w, P in posts)
    pub = sum(w * chi2(P, q) for w, P in posts)
    inf = sum(w * chi2(q, P) for w, P in posts) if all(min(P) > 0 for _, P in posts) else mp.inf
    V = 1 - exp(-I)  # tau = 1
    return V / (pub / 2), V / (inf / 2)

ok = True
print("confirming report: prior q1, posterior p1 = 1/2 with probability alpha = q1/1000")
last = 0
for q1 in ("1e-1", "1e-2", "1e-4", "1e-8", "1e-16"):
    a, b = ratios(mpf(q1), mpf(1) / 2, mpf(q1) / 1000)
    print("  q1 = %-6s  public-risk ratio %s   informed-risk ratio %s" % (q1, mp.nstr(a, 6), mp.nstr(b, 6)))
    ok &= a < 2 and b > last
    last = b
ok &= last > 30
print("symmetric binary report, posteriors 1/2 +- d: informed-risk ratio is below one")
for d in ("0.05", "0.2", "0.4", "0.49"):
    d = mpf(d)
    I = kl((mpf(1) / 2 + d, mpf(1) / 2 - d), (mpf(1) / 2, mpf(1) / 2))
    inf = 4 * d ** 2 / (1 - 4 * d ** 2)
    r = (1 - exp(-I)) / (inf / 2)
    print("  d = %s  ratio %s" % (mp.nstr(d, 3), mp.nstr(r, 6)))
    ok &= r < 1 and I <= inf / 2
print("the example of the text: q1 = 1/100, p1 = 1/2, alpha -> 0")
a, b = ratios(mpf(1) / 100, mpf(1) / 2, mpf("1e-12"))
lim = kl((mpf(1) / 2, mpf(1) / 2), (mpf(1) / 100, mpf(99) / 100)) / (chi2((mpf(1) / 100, mpf(99) / 100), (mpf(1) / 2, mpf(1) / 2)) / 2)
print("  informed-risk ratio %s, limit %s; public-risk ratio %s" % (mp.nstr(b, 6), mp.nstr(lim, 6), mp.nstr(a, 6)))
ok &= abs(b - lim) < mpf("1e-6") and abs(lim - mpf("3.3621")) < mpf("1e-3")
print("ALL CHECKS PASSED" if ok else "FAILED")
raise SystemExit(0 if ok else 1)
