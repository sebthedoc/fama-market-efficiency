"""Two-state fundamental: does permanent silence lose exactly the surplus at the ends of the belief interval?
Benchmark a=1/4, sigma_z=1, m=sqrt 2, kappa=sqrt 0.2 (and kappa=0.2).  Floating point, deterministic.
Step 1 solves the free-boundary problem (coordinate r=sqrt(1-p)).  Step 2 computes, from the stationary law of the
belief under silence, the rate |A'(0)| * (boundary push of sqrt(1-p)) * P(contrary type) and compares it with Gamma."""
import numpy as np
from math import sqrt
from scipy.integrate import solve_ivp, quad
from scipy.optimize import fsolve
a, m, R = .25, sqrt(2), sqrt(.5); fails = 0
def right(G, D0, k, end):
    c = sqrt(2*a); E0 = 2*m-k; r0 = 1e-3
    def rhs(r, y):
        h, D, w = y; g = h*r; p = 1-r*r; Em = 2*m*p-k
        gp = 2*((m*g+a/2*D-G)/Em+a/2*(1-2*p)/g+g/p)                       # from the low type's equation
        wp = -2*(-(G+a/2*D)-(a/2*(1-2*p)+g*g/p)*w)/(g*g)                  # minus W_+'' from the high type's
        return [(-2*r*gp-h)/r, 2*r*(w+Em/g), 2*r*wp]
    c1 = (G-a*D0/2)/(E0*(.5+a/(2*c*c))); w0 = (2*G+a*D0)/a; w1 = (a*E0/c)/(c*c/4+a/2)
    return solve_ivp(rhs, (r0, end), [c+c1*r0, D0+2*E0*r0/c, w0+w1*r0], rtol=1e-10, atol=1e-12, dense_output=True)
def mid(G, D1, ps, k):
    f = lambda p, D: -2*(m-k)*m/(G-m*(1-2*p)*a*D/(2*(m-k)))
    return solve_ivp(f, (ps, .5), [D1], rtol=1e-10, atol=1e-12, dense_output=True)
def res(X, k):
    G, D0, rs = X; s = right(G, D0, k, rs); h, D, w = s.y[:, -1]; g = h*rs; ps = 1-rs*rs
    return [2*m*(1-ps)-k-g*w, g*m-(G-m*(1-2*ps)*a*D/(2*(m-k))), mid(G, D, ps, k).y[0, -1]]
for k, x0 in ((sqrt(.2), [.4758, -4.8, .534]), (.2, [.572, -4.8, .45])):
    X, info, ier, _ = fsolve(res, x0, args=(k,), full_output=True, xtol=1e-11)
    G, D0, rs = X; ps = 1-rs*rs; s = right(G, D0, k, rs); t = mid(G, s.y[1, -1], ps, k)
    def coef(r):                                   # silent dynamics of r: drift b, squared diffusion v
        u = r*r; p = 1-u
        if r <= rs:
            h = s.sol(max(r, 1e-3))[0]; h = sqrt(2*a)+(h-sqrt(2*a))*min(1, r/1e-3); g = h*r; gx = -g*g/p
        else:
            D = t.sol(p)[0]; Y = a*D/(2*(m-k)); g = (G-m*(1-2*p)*Y)/m; Dp = -2*(m-k)/g
            gp = (2*m*Y-m*(1-2*p)*a*Dp/(2*(m-k)))/m; gx = g*(Y-.5*gp)+a/2*(1-2*p); h = g/r
        return (-a/2*(1-2*p)+gx-h*h/4)/(2*r), h*h/4
    I = solve_ivp(lambda r, y: [2*coef(r)[0]/coef(r)[1]], (1e-9, R), [0], rtol=1e-9, atol=1e-11, dense_output=True, max_step=.01)
    dens = lambda r: np.exp(I.sol(r)[0])/coef(r)[1]
    Z = quad(dens, 1e-9, rs, epsabs=1e-10)[0]+quad(dens, rs, R, epsabs=1e-10)[0]
    f0 = dens(1e-9)/Z; A = 2*(2*m-k)/sqrt(2*a); loss = A*(a/4)*f0*.5
    ok = ier == 1 and abs(loss-G) < 1e-5; fails += not ok
    print(f"kappa={k:.6f} Gamma={G:.6f} p*={ps:.6f} residual={np.abs(info['fvec']).max():.1e} "
          f"|A'(0)|={A:.6f} loss rate under silence={loss:.6f} {'ok' if ok else 'FAIL'}")
print("failures:", fails)
raise SystemExit(fails > 0)
