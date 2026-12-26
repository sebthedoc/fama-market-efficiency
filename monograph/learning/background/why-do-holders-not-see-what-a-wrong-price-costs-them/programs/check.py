"""Check of the closed-form figures in "Why do holders not see what a wrong price costs them?".
All parameters are invented. Standard library only; runs in under a second."""
import math
from statistics import NormalDist
N = NormalDist()
M = (N.inv_cdf(.95) + N.inv_cdf(.80)) ** 2
MB = 2 * math.log(20)
l = lambda d, e, f=0.: d * e / (1 + e) + f
wait = lambda s, x, m=M: m * (s / x) ** 2
print("test factors: fixed %.2f, open barrier %.2f, sequential %.2f" % (M, MB, 2*(.8*math.log(16)+.2*math.log(.2/.95))))
def ig(t, m, lam):
    a = math.sqrt(lam / t)
    return N.cdf(a*(t/m-1)) + math.exp(2*lam/m) * N.cdf(-a*(t/m+1))
k = .5 * math.log(20)
lo, hi = .1, 1.
for _ in range(80):
    mid = (lo+hi)/2
    lo, hi = (mid, hi) if ig(mid, 1, k) < .5 else (lo, mid)
print("open barrier: share before half the mean %.3f, median/mean %.3f" % (ig(.5, 1, k), lo))
print("wait, d=4%% e=.5 noise 15%%: %.0f years; d=6%% e=.2 noise 2.5%%: %.1f" % (wait(.15, l(.04,.5)), wait(.025, l(.06,.2))))
print("itemized line, noise .1%%: %.3f years" % wait(.001, l(.04,.5)))
tw = lambda r: .15 * math.sqrt(2 - 2*r)
print("twin at .99: %.1f; at .50: %.0f" % (wait(tw(.99), l(.04,.5)), wait(tw(.5), l(.04,.5))))
print("twin, e=1/3 f=.5%%: free of fee %.1f, same fee %.1f" % (wait(tw(.99), l(.04,1/3,.005)), wait(tw(.99), l(.04,1/3))))
G = lambda e: (.03 + .35*e) * (1 - e)
Gs = max(G(i/1e5) for i in range(1, 20001)); a = .05
print("G* = %.4f" % Gs)
for x in (.2, .5):
    A = a + x
    print("extra exit %.2f: holders %.1f%%, new buyers %.1f%%" % (x, 100*(Gs-a)/(A-a), 100*A*(Gs-a)/(Gs*(A-a))))
print("new buyers, instant exit %.1f%%" % (100*(1-a/Gs)))
v, e = max((1 - (i/1e5)/(1 - a/(.03+.35*i/1e5)), i/1e5) for i in range(1, 20001) if .03+.35*i/1e5 > a)
print("non-buyers %.1f%% at e = %.4f" % (100*v, e))
A = .02
for d in (.06, .25):
    e0 = A/(d-A)
    print("payout %.0f%%: error %.1f%%, bill per dollar %.3f, per unit %.4f" % (100*d, 100*e0, l(d, e0), d*e0))
b, c = .35 - .03, .03 - .05          # G(e) = .05  <=>  -.35 e^2 + b e + c = 0
e1 = (b - math.sqrt(b*b + 4*.35*c)) / .7
print("renewal floor e1 = %.4f; at A = 2%% it needs d of %.1f%%; at d = 6%% it needs A of %.3f%%" % (e1, 100*A*(1+e1)/e1, 100*.06*e1/(1+e1)))
print("nobody speaks, C/V = .2, N = 10: %.3f" % (.2 ** (10/9)))
print("closing a gap: .20/4 = %.4f; with a sure payment in one year %.5f" % (.05, .05*(1-math.exp(-.04))))
