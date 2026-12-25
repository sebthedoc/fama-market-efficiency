"""Asking at the start (P=0), g near 1. Gain (times fear) in N at most (1-s)/2 for any trader; asking pays only if 1-exp(-c z) < (1-g)(1-exp(-gain))."""
from math import exp,log
import random
S=lambda t:2/(1+(1+4*t)**.5)
print("largest cost that can pay, times fear R; share of wealth at R=3")
for g in(.99,.95,.9): 
    x=-log(1-(1-g)*(1-exp(-.5))); print(g,f"{x:.4f} {100*x/3:.2f}%")
print("gains with best trading against the limit (tau=20)")
for c,v in((1,(.14656,.24785,.34050,.40838)),(3,(.23827,.33739,.40800,.45128))):
    for n,x in zip((1,4,16,64),v): print(c,n,f"gain {x:.3f} limit {(1-S(20*n))/2:.3f}  largest c z at g=0.9: {-log(1-.1*(1-exp(-x))):.4f}")
# simulation of the limit: price-taker, holding -M/c, M a martingale of variance V; money times c
random.seed(1); V=.8; N=400; g=[]
for _ in range(4000):
    M=0;W=0
    for i in range(N):
        d=random.gauss(0,(V/N)**.5); W+=-M*d; M+=d
    g.append(W+M*M/2)
m=sum(g)/len(g); print("simulated sure gain",round(m,4),"sd",round((sum((x-m)**2 for x in g)/len(g))**.5,4),"formula",V/2)
