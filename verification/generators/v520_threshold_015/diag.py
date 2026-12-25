import math
import an3 as an
from run import excess
REF = an.Fc(0.1/3, 0.15)
for lab, p in (('best', 'conf'), ('D3', 'd3')):
    data = an.load([f'out/{p}_{c:02d}.bin' for c in range(8)]); n = data['n']
    # how extreme is each record in any control (standard deviations from the mean)
    score = [0.0]*n; which = [None]*n
    for i in range(4):
        for f in an.ID_CTL:
            c = data['c'][i][f]; m = sum(c)/n; s = math.sqrt(sum((v-m)**2 for v in c)/n) or 1
            for k, v in enumerate(c):
                z = abs(v-m)/s
                if z > score[k]: score[k] = z; which[k] = (i, f - an.F_DI)
    top = sorted(range(n), key=lambda k: -score[k])[:6]
    print(lab, 'most extreme records (z, level, control index):', [(k, round(score[k]), which[k]) for k in top])
    print('  their raw identity value minus mean, level 0:', ['%.3g' % (data['c'][0][an.F_ID][k] - sum(data['c'][0][an.F_ID])/n) for k in top])
    for thr in (1e9, 30, 15):
        keep = [k for k in range(n) if score[k] < thr]
        sub = {'c': [[[col[k] for k in keep] for col in lv] for lv in data['c']], 'dt': data['dt'], 'n': len(keep)}
        for how, nm in ((an.residuals, 'ols'), (an.crossfit, 'cross')):
            y = an.combine(how(sub), an.weights([1,2,4,8], 3)); e, se = an.stat(y)
            print('  drop z>%g: kept %d  %s %.3f se %.3f' % (thr, len(keep), nm, (e-REF)*1e5, se*1e5))
        # fewer controls: the second/third-order set reduced to its first terms
        few = [an.F_DI+j for j in (0,1,2,3,4,5,10,11,12,13,14,15,22,23,24,25,26,27,28,29,30,31,32,33,34,35)] + [an.F_BD+j for j in range(4)]
        y = an.combine(an.crossfit(sub, ctl=few), an.weights([1,2,4,8], 3)); e, se = an.stat(y)
        print('  drop z>%g: cross-fit, 30 controls %.3f se %.3f' % (thr, (e-REF)*1e5, se*1e5))
