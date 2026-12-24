"""Closed forms of the one-pole self-centred control in ball arithmetic (python-flint, 200 bits): the three printed
differences, their signs and the standing conditions. Exit code 1 if any check is false or undecided."""
import sys
from flint import arb, ctx
ctx.prec = 200
a=arb('0.3'); v=arb('0.2'); T=arb('7.50667866457335721282'); Sig=arb(1)
b=arb('1.77136'); g=arb('20.04064'); rho=arb('4.16529')
lv=(Sig-2*a*v).sqrt(); bv=lv/v
J0=lv-lv**2/(2*T*v); lam=Sig/(2*T*v*v)-a/lv
R=(a*a*rho*rho+(b*rho+g)**2).sqrt(); al=(a*a+rho*rho+b*b+2*R).sqrt()
vsm=(rho*rho+R)/(2*R*al); K=(R-a*al+a*a)/(g+b*(rho-a)); P=(1-K*K)/(2*a); G=K-(al-a-rho)/(2*T)
vsm0=1/(2*(a*a+bv*bv).sqrt())

half = lambda k: arb(1) / (2 * arb(10) ** k)
rad = lambda x: x.rad() < arb(10) ** -50
checks = [
    ("0 < v < Sigma/(2a)", v > 0 and 2 * a * v < Sig),
    ("b_v <= T", bv <= T), ("lambda > 0", lam > 0),
    ("G - J0 rounds to 0.000999960", abs(G - J0 - arb("0.000999960")) < half(9)),
    ("v_sm - v_sm0 rounds to -0.012448377", abs(vsm - vsm0 + arb("0.012448377")) < half(9)),
    ("P - v rounds to 0.033714537 or 0.033714538", abs(P - v - arb("0.033714537")) < 2 * half(9)),
    ("signs", G > J0 and vsm < vsm0 and P > v),
    ("radii below 1e-50", rad(G - J0) and rad(vsm - vsm0) and rad(P - v)),
    ("b_v rounds to 4.6904", abs(bv - arb("4.6904")) < half(4)),
    ("lambda rounds to 1.3454", abs(lam - arb("1.3454")) < half(4)),
    ("lambda (P - v) rounds to 0.0454 and exceeds G - J0",
     abs(lam * (P - v) - arb("0.0454")) < half(4) and lam * (P - v) > G - J0),
]
print("G-J0 =", G - J0); print("v_sm-v_sm0 =", vsm - vsm0); print("P-v =", P - v)
print("b_v =", bv); print("lambda =", lam); print("lambda (P-v) =", lam * (P - v))
bad = [name for name, ok in checks if not ok]
for name, ok in checks:
    print("PASS" if ok else "FAIL", name)
sys.exit(1 if bad else 0)
