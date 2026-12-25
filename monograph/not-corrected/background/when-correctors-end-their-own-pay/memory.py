"""Endless memory: the crowd gives up when the price is k or more below its highest level since date 0.
All nonrandom equilibria on the integer grid (value 0, dates 0..T, last position 0)."""
def enum(b,s,k,c,T,cap=60):
    out=[]
    def go(t,bt,top,ps,xs):
        if t==T+1:
            if xs[-1]==0: out.append((tuple(ps),tuple(xs)))
            return
        base=bt+(s if t==0 else 0)
        if t==0: cand=range(base-cap,base+cap+1)
        else:
            l,x=ps[-1],xs[-1]; cand=[l-c] if x>0 else [l+c] if x<0 else range(l-c,l+c+1)
        for p in cand:
            x=base-p
            if abs(x)>cap: continue
            taught=t>=1 and top-p>=k
            go(t+1,0 if taught else bt,max(top,p) if t else p,ps+[p],xs+[x])
    go(0,b,0,[],[]); return out
for (b,s,k,c) in ((10,20,15,2),(10,20,11,1),(10,20,11,5),(14,20,15,3),(30,20,10,2)):
    E=enum(b,s,k,c,12); print('b=%d s=%d k=%d c=%d: %d equilibria'%(b,s,k,c,len(E)))
    for p,x in E[:4]: print('   ',p)
