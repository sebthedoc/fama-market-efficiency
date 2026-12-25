"""Queue runner: python3 q.py jobs.json . One instance only (lock). Skips finished chunks. Starts a new process only while
total CPU use is below 82 %, at most 9; if use exceeds 90 % it starts nothing. One thread per process, nice 10."""
import subprocess, time, os, re, sys, json, fcntl
lock = open('q.lock', 'w'); fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
MAXP = 9
ONE = {k: '1' for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS')}
def cpu():
    o = subprocess.run(['top', '-l', '2', '-n', '0', '-s', '3'], capture_output=True, text=True, timeout=60).stdout
    return 100 - float(re.findall(r'([\d.]+)% idle', o)[-1])
def done(n):
    p = f'out/{n}.err'
    return os.path.exists(p) and 'done' in open(p).read()
todo = [j for j in json.load(open(sys.argv[1])) if not done(j[0])]
running, nxt = {}, 0.0
while todo or running:
    for n, pr in list(running.items()):
        if pr.poll() is not None:
            print(time.strftime('%H:%M:%S'), n, 'rc', pr.returncode, 'left', len(todo), 'running', len(running) - 1, flush=True)
            del running[n]
    if todo and len(running) < MAXP and time.time() >= nxt:
        u = cpu()
        if u < 82 or (not running and u < 90):
            n, args, env = todo.pop(0)
            running[n] = subprocess.Popen(['nice', '-n', '10'] + args, stderr=open(f'out/{n}.err', 'w'), env={**os.environ, **ONE, **env})
            nxt = time.time() + 8
        else:
            nxt = time.time() + 30
    time.sleep(2)
print('all done', flush=True)
