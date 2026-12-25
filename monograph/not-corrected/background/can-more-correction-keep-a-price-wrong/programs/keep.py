"""Section 5 of the text, own program. F = vB, Z = lam(z-1), money w, stake L w above e0, anything up to it at e0."""
import math
def run(a,v,b,c,mu,s,F,L,w,e0,y,om=0.,T=400.,h=2e-3):
    """b(e), c(e); Z' = s e - mu Z; k = y e0. Returns first date off e0 (after reaching it), peak, end error, end date"""
    Z=0.;t=0.;pk=0.;held=None;off=None;x=0.
    def split(F,Z,w):
        e=F-Z
        if e<=e0 or w<=0: return max(e,0.) if True else e,0.
        x=min(e-e0,L*w);return e-x,x
    e,x=split(F,Z,w)
    while t<T:
        F2=F+h*((F*b(e)+c(e))*(1-F/v)-a*F);Z2=Z+h*(s*e-mu*Z)
        # money: solve w2 with e2 (losses by the move of e included)
        w2=w
        for _ in range(6):
            e2,x2=split(F2,Z2,w2);w2=max(0.,w+x*(-(e2-e)+h*(y*e-y*e0))-om*w*h)
        F,Z,w,e,x=F2,Z2,w2,e2,x2;t+=h
        if e>pk: pk=e
        if abs(e-e0)<1e-9: held=t if held is None else held
        elif held is not None and off is None and e>e0*1.01: off=t
        if F-Z<=0 and t>1: return off,pk,0.,t
    return off,pk,e,t
print('A. won by the price, n = 6 (a .5, k .3, w .1, v 20), bet pays above 0.5, L = 1')
for W in(0,.01,.1,1,1.4,1.5,3): print('  money %5.2f: off e0 at %s, peak %.2f, end error %.3f at %.0f'%((W,)+run(.5,20.,lambda e:0.,lambda e:3*max(e,0),.1,.3,1.,1.,W,.5,.1)))
print('B. the joined theorem\'s own model (c = 0): b = .5 + 8e, a = v = 1, lam = .5, n = mu(1+3e), start F = .8, L = .5, y = .3')
for mu in(.02,.1,.2):
  for e0,W in((.15,0),(.15,.01),(.15,.1),(.15,3),(.10,3)): print('  mu %.2f stop %.2f money %5.2f: peak %.2f, end error %.3f at %.0f'%((mu,e0,W)+run(1.,1.,lambda e:max(0,.5+8*e),lambda e:0.,mu,1.5*mu,.8,.5,W,e0,.3)[1:]))
print('C. money that drains, case A; rule ln(L W/x*)/om, x* = .609')
for W,om in((3,.05),(10,.05),(10,.02),(30,.05)):
    r=run(.5,20.,lambda e:0.,lambda e:3*max(e,0),.1,.3,1.,1.,W,.5,.1,om);print('  money %d drain %.2f: rule %.0f, off e0 at %.0f, peak %.2f, end %.3f at %.0f'%((W,om,math.log(W/.6087)/om,r[0] or -1)+r[1:]))
