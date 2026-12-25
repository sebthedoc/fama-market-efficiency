"""Numbers of the appendix on noisy knowledge of one whole: constants, their ratio, the integrals."""
from math import gamma, pi, sqrt, sinh, exp, log
B = lambda a, b: gamma(a)*gamma(b)/gamma(a+b)
v, h = B(.25, .25)/sqrt(2)/pi, B(.25, 1.5)/2/pi
C, low, eq = v**3*h, 16/(3*pi**4), 1.5*sqrt(3)
print(f"C = {C:.6f}, bound {low:.6f}, ratio of errors {(C/low)**(1/3):.4f}, replies {eq:.6f}, V larger by {100*((eq/C)**(1/3)-1):.4f} per cent")
# the two integrals over phi, with phi = u^2 to remove the root at 0
n, U = 200000, 6.0
du = U/n
sv = sh = 0.
for i in range(n):
    u = (i+.5)*du; p = u*u; r = sqrt(2*sinh(2*p))
    sv += 2*u/r*du; sh += exp(-2*p)*r*2*u*du
print(f"V: {4/pi*sv:.6f} = {v:.6f};  integral of h: {2/pi*sh:.6f} = {h:.6f}")
