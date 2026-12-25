"""Doubt. Value +1 or -1 (even), chance g0 that one person knows. The knower can trade at most at rate c (chance orders: sd 1 a root year) and does so all the time.
Only x = c^2 t matters. Orders after t: y = sqrt(t) z in N. Belief and price in closed form; averages over z by quadrature."""
import numpy as np
z=np.linspace(-9,9,40001); w=np.exp(-z*z/2); w/=w.sum()
print("g0, x=c^2 t: mean g in N, typical error in N (value sd = 1), error if g were 1, share of the way K has closed: 1 - left variance")
for g0 in(.99,.9,.5):
    for x in(.25,.5,1,2,4,9,16,25):
        a=np.sqrt(x)*z; L=np.exp(-x/2)*np.cosh(np.clip(a,-600,600)); g=g0*L/(1-g0+g0*L); P=g*np.tanh(a)
        aK=a+x; k=(w*np.tanh(aK)).sum()
        print(g0,x,round(float((w*g).sum()),2),round(float((w*P*P).sum()**.5),2),round(float((w*np.tanh(a)**2).sum()**.5),2),round(float(k),2))
print("g0, x of the highest error, its size, x where it has halved")
def e(g0,x):
    a=np.sqrt(x)*z;L=np.exp(-x/2)*np.cosh(a);g=g0*L/(1-g0+g0*L);return (w*(g*np.tanh(a))**2).sum()**.5
X=np.arange(.1,30,.1)
for g0 in(.99,.9,.5):
    y=np.array([e(g0,x) for x in X]);i=y.argmax();print(g0,round(X[i],1),round(float(y[i]),2),round(X[i:][y[i:]<y[i]/2][0],1))
