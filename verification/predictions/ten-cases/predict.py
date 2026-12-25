from math import sqrt,inf
g,ph=3,.015
def show(n,B,C,N1,N2): print(f"{n:38s} budget {B:>16s} | cost rule {C:>18s} | N1 {N1:>7s} | N2 {N2:>7s}")
P=lambda x:f"{100*x:.2f}%"
def C(c,d): return P(c/(d+.25))+f" ({100*c/(d+1):.1f}-{100*c/(d+.1):.0f})"
bud=lambda v,sh,d:v*sqrt(g*ph*sh/2)/d
def B(v,sh): return P(bud(v,sh,.25))+f" ({100*bud(v,sh,1):.2g}-{100*bud(v,sh,.1):.2g})"
v=.32
c=.035; show("1 twins","0",C(c,.042),P(c/.042),P(v*sqrt(1/.042)))
show("2 convertible","0",P(.00125),P(.00125),P(v*sqrt(1/250)))
show("3 Palm","0",P(.365*.75),P(.365*.75),P(v*sqrt(.75)))
show("4 Treasury/TIPS, per year","0",P(.05*ph),P(.05*ph),"n/a")
for n in ("5 A and B shares","6 put warrants"): show(n,"0","no bound","none","n/a")
c=.0017+ph+.0086; show("7 UK funds","0",C(c,.041),P(c/.041),P(.15*sqrt(1/.041)))
c=.043+ph; show("8 Germany Fund","0",C(c,.042),P(c/.042),P(.15*sqrt(1/.042)))
show("9 two exchanges","0",P(.03+ph*.25),P(.03+ph*.25),P(.5))
T=.25; show("10 bet far from date",P(sqrt(.21/T)*T*sqrt(g*ph/3)),"-",P(ph*T),P(sqrt(.21)))
show("11 whole market",B(.15,.986),"-",P(.0167/.25),P(.15*2))
show("12 own part, large stock",B(.25,.014/500),"-",P(.0167/.25),P(.25*2))
show("13 small stock, own correctors",B(v,1),"-",P(.058/.25),P(v*2))
print("market gap over large stock's own gap (no d):",bud(.15,.986,1)/bud(.25,.014/500,1))
print("gamma phi/nu at nu=.25:",g*ph/.25,"; range",g*.01/1,g*.02/.1,"; limit .17")
