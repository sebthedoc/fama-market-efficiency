import glob, an2 as an, math
rows,m,d=an.load(sorted(glob.glob('out/pilot_*.bin'))); ref=an.Fc(0.1/3,0.15)
T=len(rows)*100
old=list(range(an.F_DI,an.F_DI+22))+[an.F_BD+i for i in range(4)]
new=an.ID_CTL
print('records',len(rows))
def est(w,ctl):
    y=[sum(w[i]*r[i][0] for i in range(4)) for r in rows]
    (e,se,se0),=an.cv([y],[[r[i][f] for r in rows] for i in range(4) if True for f in ctl])
    return (e-ref*sum(w))*1e5,se*1e5,se0*1e5
for name,w in [('dt=%g'%(m[i]*d),[1 if j==i else 0 for j in range(4)]) for i in range(4)]+[('quad124',[8/3,-2,1/3,0]),('cubic',an.weights(m,3)),('fine-quad8',an.weights(m,2))]:
    a=est(w,old); b=est(w,new); v=est(w,old[:0])
    print('%-10s none %.2f | old controls %8.1f se %.2f | with 2nd/3rd order %8.1f se %.2f | var ratio %.1f | sigma2 per unit time (units 1e-10) old %.3g new %.3g'%(name,v[1],a[0],a[1],b[0],b[1],(a[1]/b[1])**2,a[1]**2*T,b[1]**2*T))
