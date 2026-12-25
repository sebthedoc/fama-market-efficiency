import glob, math, sys
import an3 as an
D = an.load(glob.glob(sys.argv[1])); n = D['n']
rows = []
for i in range(4):
    for f in an.ID_CTL:
        c = D['c'][i][f]; m = sum(c)/n; s = math.sqrt(sum((v-m)**2 for v in c)/n) or 1
        for k, v in enumerate(c):
            if abs(v-m)/s > 15: rows.append((abs(v-m)/s, k, i, f-an.F_DI, v, s))
for z, k, i, j, v, s in sorted(rows, reverse=True)[:6]:
    med = lambda f: sorted(D['c'][i][f])[n//2]
    print('rec %d level %d control %d: %.0f sd (value %.3g, sd %.3g) | record v %.3f (median %.3f) c2 %.3f (%.3f) e2-v %.3f id %.4f (%.4f)' % (k, i, j, z, v, s, D['c'][i][an.F_V][k], med(an.F_V), D['c'][i][an.F_C2][k], med(an.F_C2), D['c'][i][an.F_E2][k], D['c'][i][an.F_ID][k], med(an.F_ID)))
