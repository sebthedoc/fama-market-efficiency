"""Verifies boxes.jsonl alone: no solver, no part of certify_H.py used in the check (cover.py imports it but only its own functions are called)."""
import sys,json; from fractions import Fraction as F; from cover import parts,box,k,tail
part=int(sys.argv[1]);R=[json.loads(l) for l in open('boxes.jsonl')]
assert F(R[0]['x'][0])==0 and F(R[-1]['x'][1])==100 and all(u['x'][1]==v['x'][0] for u,v in zip(R,R[1:]))
for r in R[part::4]:
    x0,x1=map(F,r['x']);s=[F(t) for t in r['s']];K=k(x1);assert s[0]<=max(4,2*x0) and all(a<b for a,b in zip(s,s[1:])) and len(s)==len(r['psi'])+1
    for a,b,p in zip(s,s[1:],r['psi']):
        assert box(parts([F(t,2**24) for t in p['A']],[F(t,2**15) for t in p['P']],[F(t,2**15) for t in p['Q']]),x0,x1,a,b,K) is not None
    assert tail(s[-1],K);print(r['i'],'ok',len(r['psi']))
