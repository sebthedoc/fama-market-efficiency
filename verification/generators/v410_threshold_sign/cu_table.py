"""Values of the proved lower bound (floating-point quadrature) for the profile of cube_constant_upper.tex, against
F_c(k/3) and against the leading order.  Units Sigma = sigma_z = 1, L = 1, kappa = u, a = 3u/2.  u^3 = 2k/(3 V0)."""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import math
from scipy.integrate import quad
def soft(a, M):
    U = lambda s: 0. if s < 1 else (.5 * M * (s - 1) ** 2 if s < 2 else M * (s - 1.5))
    r = lambda s: math.exp(-U(s) - a * s * s / 2); e1 = 1 + 6 / math.sqrt(M); e2 = max(2, e1) + 60 / M
    I = lambda g: quad(g, 0, 1)[0] + quad(g, 1, min(2, e1))[0] + quad(g, min(2, e1), e2)[0]
    Z = I(r); V = I(lambda s: s * s * r(s)) / Z; f = lambda s: min(M * max(s - 1, 0), M)
    m = I(lambda s: s * f(s) * r(s)) / Z; Ef = I(lambda s: f(s) * r(s)) / Z
    R = 1 + M ** -.25; tail = math.sqrt(max(I(lambda s: max(s - R, 0) ** 2 * r(s)) / Z, 0)); tau = R * R / 2 + R / min(M * (R - 1), M)
    return V, m, Ef, a * math.sqrt(V) * (tau * a * math.sqrt(V) / 2 + tail), a * math.sqrt(V)
print('     u       k/V0      F_c(k/3)   bound (M = inf)   (1-bound)/(1-F_c)   V/V_*    1-3u/2-1.1u^2   same bound at finite M = 1e4')
for u in (.4, .2, .1, .05, .025, .01, .001):
    a = 1.5 * u; g = lambda s: math.exp(-a * s * s / 2); z = quad(g, 0, 1)[0]; v = quad(lambda s: s * s * g(s), 0, 1)[0] / z
    hard = (1 - a * v) * (1 - u) - a * a * v / 4 - u * a * math.sqrt(v); F = (1 - u) ** 1.5
    V, m, Ef, q, p = soft(a, 1e4); S = m - q - u * (Ef + p)
    low = 1 - 1.5 * u - 1.1 * u * u; assert hard >= low and F - hard <= 2 * u * u
    print('%.4f  %.3e  %.6f   %.6f          %.5f             %.4f   %.6f        %.6f' % (u, 1.5 * u ** 3, F, hard, (1 - hard) / (1 - F), 3 * v, low, S))
