"""A like kind of n things as one thing: tau -> n tau, fear -> fear root n; against n things of separate luck."""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from contra import run
print("tau fear n | like kind: error with, without, share left, trace at most | separate: trace at most, n times")
for tau,c in((2,1),(2,3),(20,1),(20,3)):
    W1=run(tau,1,c)[3]
    for n in(1,4,16,64):
        h,e,no,W,*_=run(n*tau,1,c*n**.5,8000); print(f"{tau:3} {c} {n:3} | {e:.2f} {no:.2f} {e/no:.2f} {W:.3f} | {n*W1:.2f}")
