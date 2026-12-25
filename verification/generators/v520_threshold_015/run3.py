"""Driver for DESIGN3.md. Resumable. At most 9 one-thread processes; total CPU kept between 80 and 90 %."""
import subprocess, time, os, re, signal, fcntl

BEST, D3 = (15.416, 1.3582), (15.23, 1.354)
ONE = {k: '1' for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS')}

def done(n):
    p = f'out/{n}.err'
    return os.path.exists(p) and 'done' in open(p).read()

def job(name, rule, seed, N=256, H=5, d=0.0005, binary=None, fa=None, ec=None):
    cmd = ['nice', '-n', '10', './' + (binary or f'h{N}'), '0.15', '0.1', str(rule[0]), str(rule[1]), '0', '0', '1', str(H), str(d),
           '1,2,4,8', '100', '100', '60', str(seed), f'out/{name}.bin', name, 'x']
    env = {k: str(v) for k, v in (('FA', fa), ('EC', ec)) if v is not None}
    return name, cmd, env

def cpu():
    o = subprocess.run(['top', '-l', '2', '-n', '0', '-s', '3'], capture_output=True, text=True).stdout
    return 100 - float(re.findall(r'([\d.]+)% idle', o)[-1])

jobs = [job(f'tr3_{s}', BEST, s, d=0.00025) for s in (4301, 4302, 4303)]
for c in range(32):
    jobs.append(job(f'f_{c:02d}', BEST, 7000 + c))
    if c % 2 == 0:
        jobs.append(job(f'f3_{c//2:02d}', D3, 7000 + c // 2))
for c in range(4):
    s = 7000 + c
    jobs += [job(f'q128_{c}', BEST, s, N=128), job(f'q512_{c}', BEST, s, N=512), job(f'qwin_{c}', BEST, s, N=512, H=10),
             job(f'qdbl_{c}', BEST, s, binary='h256d'), job(f'qfa_{c}', BEST, s, fa=4),
             job(f'qlo_{c}', BEST, s, ec=3.5), job(f'qhi_{c}', BEST, s, ec=4.5)]
jobs += [job(f'sf_{c:02d}', BEST, 8000 + c, d=0.00025) for c in range(8)]

lock = open('q.lock', 'w'); fcntl.flock(lock, fcntl.LOCK_EX)     # waits for my training queue q.py
todo = [j for j in jobs if not done(j[0])]
running, paused, last = {}, [], 0
limit = 2                      # processes allowed to be awake; moved by the measured total CPU use
while todo or running:
    for n, pr in list(running.items()):
        if pr.poll() is not None:
            if not done(n):
                raise SystemExit(f'{n} failed rc={pr.returncode}')
            del running[n]
    if time.time() - last > 20:
        u = cpu()
        if u > 90: limit = max(0, limit - (2 if u > 95 else 1))
        elif u < 80 and limit < 9: limit += 1
        print(f'{time.strftime("%H:%M")} cpu {u:.0f}% limit {limit} awake {len(running) - len(paused)} paused {len(paused)} left {len(todo)}', flush=True)
        last = time.time()
    paused = [n for n in paused if n in running]
    awake = [n for n in running if n not in paused]
    while len(awake) > limit:                       # pause my own newest processes
        n = awake.pop(); running[n].send_signal(signal.SIGSTOP); paused.append(n)
    while len(awake) < limit and paused:
        n = paused.pop(0); running[n].send_signal(signal.SIGCONT); awake.append(n)
    while todo and len(awake) < limit:
        n, cmd, env = todo.pop(0)
        running[n] = subprocess.Popen(cmd, stderr=open(f'out/{n}.err', 'w'), env={**os.environ, **ONE, **env})
        awake.append(n)
    time.sleep(3)
subprocess.run(['python3', 'result3.py'], check=True, env={**os.environ, **ONE})
print('all done', flush=True)
