"""Expansion in phi without a bill, any gamma, in exact fractions. Checks order 3 of the price equation and the rate.
F=phi/(1+a)+c3 phi^3, H=phi^2/(4(1+a)^2), b=(gamma-1)/gamma, u=phi-F, S=1/(1+u F_a)."""
from fractions import Fraction as Q
bad=0
for a in (Q(1,10),Q(1,2),Q(1),Q(7,3),Q(20)):
    for g in (Q(1,2),Q(1),Q(3),Q(10)):
        b=(g-1)/g; c3=a*a*((g+1)+(g+3)*a)/(2*g*(1+3*a)*(1+a)**5)
        u1=a/(1+a); Fa1=-1/(1+a)**2; Faa1=2/(1+a)**3; s2=-u1*Fa1          # S = 1 + s2 phi^2
        hed=b*a*(-Q(1,2))/(1+a)**3                                          # hedging factor 1 + hed phi^2
        lhs=3*c3; rhs=u1/a*(s2+hed)-c3/a+u1*u1*Faa1/(2*g); bad+=lhs!=rhs
        rate=2*s2+hed-c3/u1-c3*(1+a)                                        # S^2 (u/a)(1+hed)/F - 1, over phi^2
        bad+=rate!=a*(1+4*a)/((1+a)**3*(1+3*a))
print('failures:',bad,'of 40')
f=lambda a:a*(1+4*a)/((1+a)**3*(1+3*a)); m=max((f(i/1000),i/1000) for i in range(1,20000)); print('largest factor and a:',m)
