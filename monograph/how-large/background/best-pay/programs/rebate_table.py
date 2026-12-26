"""Reads rebate_a0.out and rebate_a0_scaled.out: loss ratio sqrt(V X2) (Sigma=s=1, a=0) and the proved upper bound."""
import math
for F in ("rebate_a0.out", "rebate_a0_scaled.out"):
    print(F)
    for l in open(F):
        x, y = l.split('|'); a, T, r, B, dt, dx, H, s = map(float, x.split()); V, A, X, Xh, m = map(float, y.split())
        A /= math.sqrt(V); u = r/math.sqrt(V) if T else math.inf
        ub = math.sqrt(1+2*u*A+u*u)/(1+u*A) if T else 1/A
        print(f"  T={T:g} r={r:g} dt={dt:g} dx={dx:g} V={V:.4f} r/sd={u:.3f} A={A:.4f} revenue/ceiling={m:.4f} ratio={math.sqrt(X*V):.4f} bound={ub:.4f}")
