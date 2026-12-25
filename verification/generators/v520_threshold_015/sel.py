import glob, math
import an3 as an
D = an.load(glob.glob('out/tr_g256_5_*.bin')); n = D['n']; ref = an.Fc(0.1/3, 0.15); w = an.weights([1,2,4,8], 3)
DI = an.F_DI; BD = an.F_BD
sets = {'all': an.ID_CTL,
        'no dmu4, dmu3sq': [DI+i for i in range(40)] + [BD, BD+1],
        'no high powers of c': [DI+i for i in range(40) if i not in (6,7,17,20,28,39)] + [BD, BD+1],
        'core20': [DI+i for i in (0,1,2,4,12,13,14,22,23,25,26,27,29,30,32,34,35,37)] + [BD, BD+1],
        'core10': [DI+i for i in (0,1,22,23,25,27,29,30,34,35)] + [BD, BD+1]}
for name, ctl in sets.items():
    out = [name]
    for how in (an.residuals, an.crossfit):
        y = an.combine(how(D, ctl=ctl), w); e, se = an.stat(y)
        srt = sorted(y, key=lambda v: -abs(v - e)); tr, _ = an.stat(srt[10:])
        sd = se*math.sqrt(n); kurt = sum((v-e)**4 for v in y)/n/(sum((v-e)**2 for v in y)/n)**2
        out.append('%.3f(%.3f) minus10: %.3f max %.0fsd kurt %.0f' % ((e-ref)*1e5, se*1e5, (tr-ref)*1e5, abs(srt[0]-e)/sd, kurt))
    print(' | '.join(out))
