"""Driver for DESIGN.md. Resumable: finished chunks are skipped."""
import subprocess, time, os, re, math, json, glob
import an3 as an

LEV, D = '1,2,4,8', 0.0005
M0, L0 = 15.23, 1.354
PAR = 4    # filter processes; 5 cores at most in all (instruction of 25 Dec 06:58), one thread each
ONE = {k: '1' for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS')}

def done(n):
    p = f'out/{n}.err'
    return os.path.exists(p) and 'done' in open(p).read()

def job(name, M, L, seed, N=256, H=7, d=D, binary=None, fa=None):
    cmd = ['nice', '-n', '10', './' + (binary or f'f{N}'), '0.15', '0.1', f'{M:.5f}', f'{L:.5f}', '0', '0', '1', str(H), str(d), LEV,
           '100', '100', '60', str(seed), f'out/{name}.bin', name, 'x']
    return name, cmd, ({'FA': str(fa)} if fa is not None else {})

def run(jobs):
    todo = [j for j in jobs if not done(j[0])]
    running, last = {}, time.time()
    while todo or running:
        for n, pr in list(running.items()):
            if pr.poll() is not None:
                if not done(n):
                    raise SystemExit(f'{n} failed rc={pr.returncode}')
                del running[n]
        while todo and len(running) < PAR:
            n, cmd, env = todo.pop(0)
            running[n] = subprocess.Popen(cmd, stderr=open(f'out/{n}.err', 'w'), env={**os.environ, **ONE, **env})
        time.sleep(3)
        if time.time() - last > 300:
            print(f'processes {len(running)} left {len(todo)}', flush=True)
            last = time.time()

REF = an.Fc(0.1 / 3, 0.15)

def records(names, target=an.F_ID, ctl=an.ID_CTL, how=an.residuals):
    """cubic-in-dt adjusted records, as excess x 1e5"""
    data = an.load([f'out/{n}.bin' for n in names])
    m = [round(x / data['dt'][0]) for x in data['dt']]
    y = an.combine(how(data, target, ctl), an.weights(m, 3))
    return [(v - REF) * 1e5 for v in y], data

def excess(names, **kw):
    y, data = records(names, **kw)
    e, se = an.stat(y)
    return e, se, data

def stage1(Mc, Lc, seeds, tag):
    pts = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
    jobs = [job(f'{tag}_{i+1}{j+1}_{c}', Mc * (1 + .08 * i), Lc * (1 + .02 * j), s, N=128) for c, s in enumerate(seeds) for i, j in pts]
    run(jobs)
    val = {(i, j): excess([f'{tag}_{i+1}{j+1}_{c}' for c in range(len(seeds))])[:2] for i, j in pts}
    X = [[1, i, j, i * i, j * j, i * j] for i, j in pts]
    G = [[sum(r[a] * r[b] for r in X) for b in range(6)] for a in range(6)]
    c = an.solve(G, [sum(r[a] * val[p][0] for r, p in zip(X, pts)) for a in range(6)])
    det = 4 * c[3] * c[4] - c[5] ** 2
    m = (-2 * c[4] * c[1] + c[5] * c[2]) / det
    l = (-2 * c[3] * c[2] + c[5] * c[1]) / det
    concave = c[3] < 0 and det > 0
    print(tag, {str(p): val[p] for p in pts}, 'fit', c, 'stationary', m, l, 'concave', concave, flush=True)
    inside = concave and abs(m) <= 1 and abs(l) <= 1
    best = max(pts, key=lambda p: val[p][0])
    return dict(val={f'{p[0]},{p[1]}': val[p] for p in pts}, coef=c, m=m, l=l, inside=inside, concave=concave, best=best, Mc=Mc, Lc=Lc)

if __name__ == '__main__':
    os.makedirs('out', exist_ok=True)
    s1 = stage1(M0, L0, range(1100, 1104), 'opt')
    log = [s1]
    if not s1['inside']:
        m, l = (s1['m'], s1['l']) if s1['concave'] else s1['best']
        s1 = stage1(M0 * (1 + .08 * max(-1, min(1, m))), L0 * (1 + .02 * max(-1, min(1, l))), range(1200, 1204), 'opt2')
        log.append(s1)
    if s1['inside']:
        Ms, Ls = s1['Mc'] * (1 + .08 * s1['m']), s1['Lc'] * (1 + .02 * s1['l'])
    else:
        Ms, Ls = s1['Mc'] * (1 + .08 * s1['best'][0]), s1['Lc'] * (1 + .02 * s1['best'][1])
    json.dump(dict(stages=log, Mstar=Ms, Lstar=Ls), open('out/opt.json', 'w'), indent=1)
    print('OPTIMUM', Ms, Ls, flush=True)
    jobs = []
    for c in range(40):
        jobs += [job(f'conf_{c:02d}', Ms, Ls, 2000 + c), job(f'd3_{c:02d}', M0, L0, 2000 + c)]
    run(jobs)
    jobs = [job(f'step_{c:02d}', Ms, Ls, 3000 + c, d=D / 2) for c in range(16)]
    for c in range(4):
        s = 2000 + c
        jobs += [job(f'n512_{c}', Ms, Ls, s, N=512), job(f'win_{c}', Ms, Ls, s, N=512, H=14), job(f'n128_{c}', Ms, Ls, s, N=128),
                 job(f'dbl_{c}', Ms, Ls, s, binary='f256d'), job(f'fa4_{c}', Ms, Ls, s, fa=4)]
    run(jobs)
    subprocess.run(['python3', 'result.py'], check=True)
    print('all done', flush=True)
