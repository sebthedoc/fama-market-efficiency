"""Least delay and length of one swing when units last much longer than a belief. Time in stays of a believer (a = 1)."""
import cmath,math
for w in(1.,.3,.05):
    for n,r in((.9,.5),(.9,2.),(.5,2.),(.5,.8)):
        b=n;k=r*w;B=(1-b)**2+w*w-k*k;C=w*w*(1-n)**2-k*k
        v=math.sqrt((-B+math.sqrt(B*B-4*C))/2)
        L=(-cmath.phase(-(1j*v+1-b)*(1j*v+w)/(k*(1j*v+1)))%(2*math.pi))/v
        m=(v*v*(b-w)+w*(b-1))/(1+v*v)
        print('w %.2f n %.1f k/w %.1f prompt supply calm: %s | least delay %.2f, one swing %.2f delays = %.1f stays | makers %+.3f buyers %+.3f'%(w,n,r,b<1+w+k and n<1+r,L,2*math.pi/v/L,2*math.pi/v,m,w))
