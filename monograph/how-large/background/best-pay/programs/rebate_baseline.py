"""Free entry with a rebate r per unit traded, Sigma=1, a=.5, s=1, k=.1 (2k=.2).
usage: rebate_baseline.py r dt dx H   (dt, dx, H in units in which the error is about 1)
The unit of length is sqrt(l2), l2 the error guessed from a normal gap. Capacity T solves E(|e|+r)^2 = 2k.
Prints r, V, L, least loss, ratio, E|e|/sqrt(V), revenue/ceiling."""
import subprocess, sys, math
r, dt, dx, H = map(float, sys.argv[1:5]); a, K2, EXE = .5, .2, "/tmp/rebate_filter"
b = math.sqrt(2/math.pi); l = -r*b+math.sqrt(r*r*b*b-r*r+K2); l2 = l*l
def run(T, H):
    o = subprocess.run([EXE, str(a*l2), str(T), str(r/l), "0", str(dt), str(dx), str(H), "11"], capture_output=True, text=True).stdout
    V, A, X, Xh, m = map(float, o.split("|")[1].split()); return V*l2, A*l, X, Xh, m
f = lambda T, H: (lambda z: z[0]+2*r*z[1]+r*r-K2)(run(T, H))
T0 = 1/(1+r/l*b); T1 = T0*1.05; f0, f1 = f(T0, H/6), f(T1, H/6)
for i in range(3):
    T2 = T1-f1*(T1-T0)/(f1-f0); T0, f0, T1 = T1, f1, T2; f1 = f(T1, H/6 if i < 1 else H)
V, A, X, Xh, m = run(T1, H); Tt = T1/l2
L = K2*Tt; Ls = math.sqrt(K2*(1/V-2*a))
print(f"r={r} dt={dt} dx={dx}: residual {f1:+.5f} V={V:.5f} normal-gap guess {l2:.5f} L={L:.4f} L*={Ls:.4f} ratio={L/Ls:.4f} A={A/math.sqrt(V):.4f} m/c={m/math.sqrt(1-2*a*V):.4f}", flush=True)
