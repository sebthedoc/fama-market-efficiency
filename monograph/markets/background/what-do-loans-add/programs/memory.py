"""D4 market: what must be remembered after a break for the error to die. Own code; Pi does not change when lenders move l."""
import math
a,b0,be,v,l0,C,d,c,z=.152,.105,.669,.176,.895,1.089,.049,.018,.017;g=d+z;th=1-g/a
def lives(s0=0.,dl=0.,gam=1.,T=800.,dt=.005,B=.6):
    pi=1e-6;hi=False;s=0.;x=0.;t=0.;n=0;f=math.exp(-gam*dt)
    while t<T:
        l=l0-x;k=2*l-1;eb=(1-l)/k if k>1e-6 else 1e9;eC=(-1+math.sqrt(1+4*C/l))/2 if l>0 else 1e9
        fold=eC>eb
        if hi or (not fold and pi>eC+eC**2/2-C): e=-1+math.sqrt(1+2*(pi+C));D=C
        else:
            q=(1-l)**2-2*k*pi;e=((1-l)-math.sqrt(max(q,0.)))/k if abs(k)>1e-6 else pi/(1-l);D=l*(1+e)*e
        N=e*((1+e)+(c*(1+e)-d)/a)-th*D;b=(b0+be*e)*(1-s)
        dB=B*(b*(1-B)-a);pi+=dt*(v*dB+a*(v*B-N));B+=dt*dB;t+=dt;s*=f;x*=f
        if fold and not hi and pi>=eb+eb*eb/2-l*(1+eb)*eb: hi=True
        elif hi and pi<=eC+eC*eC/2-C: hi=False;n+=1;s=min(1.,s0);x=dl;pi=max(pi,0.)
        if not hi: pi=max(pi,0.)
        if B<1e-4: return False
    return True
def border(f,lo,hi):
    if f(hi): return 'lives even at %.2f'%hi
    for _ in range(7):
        m=(lo+hi)/2
        if f(m): lo=m
        else: hi=m
    return 'dies above %.4f'%hi
if __name__=='__main__':
    import sys;w=sys.argv[1]
    for y in (20,5,2,1):
        print(w,'mean time of forgetting',y,border((lambda q:lives(s0=q,gam=1/y)) if w=='people' else (lambda q:lives(dl=q,gam=1/y)),0.,1. if w=='people' else (.8 if y<=2 else .1)),flush=True)
