import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    src=open('own_check9.py').read().split("for dt in (.001")[0]; exec(src)
R=run(.001,T=45); pts=[(r[0],1+r[1],r[2]) for r in R]
out=[];last=None
for t,p,s in pts:
    if last is None or abs(p-last[1])>.012 or t-last[0]>=.75: out.append((t,p,s)); last=(t,p)
print('price',' '.join('(%.2f,%.3f)'%(a,b) for a,b,_ in out)); print('units',' '.join('(%.1f,%.3f)'%(a,c) for a,_,c in out[::2]))
