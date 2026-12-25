"""Mean error when outside money follows past returns: W'/W = -om + r + c I, r = L(y e - e'), I = r delayed by two stages of T/2 years each.
Claim: mean e = om/(L y (1+c)) if the money lives, settled or swinging. Half-implicit steps, two lengths."""
def run(c,Td,om,T,h,a=.2,b=.8,K=2.,j=.02,L=.4,y=.5):
    F,W,e=1.,1.,max(0.,1.-.4);I1=I2=0.;A=0;lo=9;hi=0;g=2/Td
    for i in range(int(T/h)):
        F+=h*(j-a*F+b*e*(1-F/K)); G=1+h*(-om+c*I2+L*y*e)
        # e1 = F - L W1, W1 = W(G - L(e1-e)) solved for e1 if it stays above 0
        D=1-L*L*W; e1=max(0.,(F-L*W*(G+L*e))/D) if D>0 else 0.; r=L*(y*e*h-(e1-e))/h if e>0 or e1>0 else 0.
        W*=1+h*(-om+c*I2+r); I2+=h*g*(I1-I2); I1+=h*g*(r-I1); e=max(0.,F-L*W); A+=h*e
        if i*h>T/2: lo=min(lo,e);hi=max(hi,e)
    return A/T,lo,hi,W
for c,om in ((0,.14),(1.2,.14),(1.2,.25),(3,.25)):
    for h in (.01,.005):
        m,lo,hi,W=run(c,.5,om,2000,h); print(f"c={c} om={om} h={h}: mean e {m:.4f}, om/(Ly(1+c)) = {om/(.2*(1+c)):.4f}; range later {lo:.3f} to {hi:.3f}")
