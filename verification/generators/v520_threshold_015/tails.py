import sys, glob, math
import an3 as an
def extremes(files):
    D = an.load(files); n = D['n']; worst = 0; cnt = 0; score = [0.0]*n
    for i in range(4):
        for f in an.ID_CTL:
            c = D['c'][i][f]; m = sum(c)/n; s = math.sqrt(sum((v-m)**2 for v in c)/n) or 1
            for k, v in enumerate(c):
                score[k] = max(score[k], abs(v-m)/s)
    ref = an.Fc(0.1/3, 0.15)
    out = []
    for how in (an.residuals, an.crossfit):
        y = an.combine(how(D), an.weights([1,2,4,8], 3)); e, se = an.stat(y)
        sd = se*math.sqrt(n); big = max(abs(v-e) for v in y)/sd
        out.append('%.3f se %.3f (largest adjusted record %.0f sd)' % ((e-ref)*1e5, se*1e5, big))
    return 'n %d, control records > 30 sd: %d, > 15 sd: %d | ols %s | cross %s' % (n, sum(z > 30 for z in score), sum(z > 15 for z in score), *out)
for pat in sys.argv[1:]:
    print(pat, extremes(glob.glob(pat)))
