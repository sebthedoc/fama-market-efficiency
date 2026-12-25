"""Exact sums for "What teaches a crowd?" (no chance in the program).
Table of Section 7: b_t depends on the number m of dates since the last end of a passing push. Section 6: settled shares."""
def table(n, w, mu, b=10., s=20., c=2.):
    A = (1-n)*(1-w); nu = 1-mu; C = c/nu; bs = n*b/(1-A)
    N = lambda j: (nu**(j+2)-mu**(j+2))/(nu-mu)          # chance that no push ended at the last j dates
    m1 = m2 = 0.; j = 0
    while N(j) > 1e-15:
        p = N(j)-N(j+1); v = n*b*(1-A**(j+1))/(1-A); m1 += p*v; m2 += p*v*v; j += 1
    B0 = n*b*(1-A*mu*nu)/(1-A+A*A*mu*nu); assert abs(B0-m1) < 1e-9
    return bs+mu*C, m1+mu*s, (bs*bs+2*mu*C*bs+mu*C*C)**.5, (m2+2*mu*s*m1+mu*s*s)**.5
print('table: n, w, mu | average error with, without | root mean square with, without')
for n, w in ((.02, 0), (.02, .01), (.02, .05), (.02, .2), (.1, .1)):
    print('%.2f %.2f 0.02 | %.2f %.2f | %.2f %.2f' % ((n, w)+table(n, w, .02)))
print('share of the first error that stays, n/(n+w-nw):')
for n in (.004, .0021):
    for years in (5, 14):
        w = 1-.5**(1/(12*years)); print('  n=%.4f a month, half have learnt after %d years (w=%.4f): %.3f' % (n, years, w, n/(n+w-n*w)))
print('one in ten learns each year: %.2f left after ten years' % .9**10)
