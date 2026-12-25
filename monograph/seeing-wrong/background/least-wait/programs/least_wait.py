"""The least wait for proof: figures of the text and a check of Theorem 1 by simulation. Invented numbers, no market data.
Run: python3 least_wait.py   (about a minute, seed fixed)"""
import math, random
random.seed(20261226)
Z = 1.644854
Phi = lambda x: 0.5*(1 + math.erf(x/math.sqrt(2)))

def wait(M, d, s):                         # price = M times the value
    return (Z*s/(d*(1 - 1/M)))**2

print('Table 1: least years, by price over value')
print('  M        ', *['%7s' % m for m in (1.2, 1.6, 2, 2.7, 5, 10, 'any')])
for d, s in ((.04, .10), (.04, .15), (.02, .10), (.06, .05)):
    print('  d=%.2f s=%.2f' % (d, s), *['%7.0f' % wait(m, d, s) for m in (1.2, 1.6, 2, 2.7, 5, 10, 1e12)])

print('Theorem 1 by simulation: the price pushes itself up from its own past and from payouts; c = correlation of news')
def paths(delta, T, g, s, sp, c, N, dt=.25):
    """log payouts y and log price p; drift of p: m = .02 + .3*(target - gap) with a target that rises; in the right-now account + c*sp/s*delta"""
    n = int(T/dt); q = math.sqrt(1 - c*c); out = []
    for _ in range(N):
        y = p = 0.; S2 = 0.
        for i in range(n):
            m = .02 + .3*(min(1.5, .05*i*dt) - (p - y))
            u = random.gauss(0, 1); v = random.gauss(0, 1)
            p0, y0 = p, y
            y += (g + delta)*dt + s*math.sqrt(dt)*u
            p += (m + c*sp/s*delta)*dt + sp*math.sqrt(dt)*(c*u + q*v)
            S2 += (p - p0) - m*dt            # what the price adds if one knows its rule
        out.append((y - g*T, S2))
    return out
d, s, sp, g = .04, .10, .20, .02
for M, c in ((2, .3), (5, .8)):
    delta = d*(1 - 1/M); T = wait(M, d, s); N = 6000
    H = paths(0., T, g, s, sp, c, N); R = paths(delta, T, g, s, sp, c, N)
    def cut(f):                              # reject 'right now' when f is small, 5 per cent under it
        return sorted(f(*r) for r in R)[int(.05*N)]
    tests = {'payout growth alone': lambda a, b: a, 'price rule alone': lambda a, b: b,
             'half and half': lambda a, b: a/s + b/sp, 'payouts less price': lambda a, b: a/s - .5*b/sp}
    print('  M=%g c=%.1f T=%.1f:' % (M, c, T), '; '.join('%s %.3f' % (k, sum(f(*h) < cut(f) for h in H)/N) for k, f in tests.items()), '(limit 0.500)')

print("Proposition 2: years to refute 'right all the time'")
def always(M, d, s, sp, c, r):
    D = d*(1 - 1/M); return Z*Z/((D/s)**2 + ((D - r)/sp - c*D/s)**2/(1 - c*c))
for r in (0, .05, .10, .20):
    print('  M=2.7 d=.04 s=.10 sp=.20 c=.5, extra growth of the price %.2f a year: %.1f years (right now: %.0f)' % (r, always(2.7, .04, .10, .20, .5, r), wait(2.7, .04, .10)))

print('Propositions 3 and 4: borders for successors n, a = .10, d = .04, p = .05:', 1 + .04/.1, 1 + .09/.1,
      '; share for a good record at n=3, a=.05, d=.04: %.3f, share that ends it %.3f' % (1 - (1 + .04/.05)/3, 1 - 1/3))
