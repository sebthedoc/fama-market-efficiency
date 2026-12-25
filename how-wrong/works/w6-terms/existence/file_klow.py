"""boxes.jsonl with exact polynomials (cover.py), k from the interval-arithmetic series (certify_H.klow), logarithm in interval arithmetic; and: are the stored functions those that certify_H.py makes on this machine?"""
import json,sys;sys.path.insert(0,'.')
from fractions import Fraction as F
from cover import parts,box
import certify_H as c
from mpmath import iv
R=[json.loads(l) for l in open('boxes.jsonl')];n=0;w=0
for r in R:
    x0,x1=map(F,r['x']);s=[F(t) for t in r['s']];K=c.klow(x1)
    for a,b,p in zip(s,s[1:],r['psi']):
        v=box(parts([F(t,2**24) for t in p['A']],[F(t,2**15) for t in p['P']],[F(t,2**15) for t in p['Q']]),x0,x1,a,b,K);assert v is not None;n+=1;w=max(w,v/K)
    S=iv.mpf(s[-1].numerator)/s[-1].denominator;assert (2+iv.log(4*S)).b<(S*K.numerator/K.denominator).a
print('stored file: %d boxes and all 76 ends hold with k and ln in interval arithmetic; largest bound/k %.4f'%(n,float(w)))
old=c.nodes;same=tot=0
for i in range(0,76,15):
    rec=[]
    def nodes(l,ps,s,**k):
        r=old(l,ps,s,**k);rec.append(r);return r
    c.nodes=nodes;c.run(F(R[i]['x'][0]),F(R[i]['x'][1]))
    made=[([int(a*2**24) for a in A],[int(a*2**15) for a in P],[int(a*2**15) for a in Q]) for A,P,Q in rec]
    for p in R[i]['psi']:tot+=1;same+=(p['A'],p['P'],p['Q']) in made
print('functions made anew on this machine, sample: %d of %d equal to the stored ones'%(same,tot))
