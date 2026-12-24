"""Checks for the section on waiting, non-existence and an explicit equilibrium
of the capacity game.  Floating point only; seeds fixed.  numpy + scipy.
Usage: python3 verify_capacity_eq.py            runs the five parts, three at a time, and prints them in order
       python3 verify_capacity_eq.py PART       runs one part (1 to 5)."""
import sys, subprocess
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from math import sqrt, log, pi, exp
from scipy.stats import norm
from scipy.special import log_ndtr
from scipy.integrate import quad

if len(sys.argv) == 1:
    def one(i): return subprocess.run([sys.executable, __file__, str(i)], capture_output=True, text=True)
    with ThreadPoolExecutor(3) as ex: res = list(ex.map(one, range(1, 6)))
    for r in res: print(r.stdout + r.stderr, end='')
    bad = sum(r.returncode != 0 for r in res)
    print('parts with failures:', bad); sys.exit(bad)
PART = int(sys.argv[1])
fails = 0
def chk(name, a, b, tol):
    global fails
    ok = abs(a-b) <= tol; fails += (not ok)
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {a:.6f} vs {b:.6f} (tol {tol:.2g})")
def chkle(name, a, b):
    global fails
    ok = a <= b; fails += (not ok)
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {a:.6f} <= {b:.6f}")
phi, Phi = norm.pdf, norm.cdf

sz, H, vk = 1.0, 1.0, 1.0
def params(R, u):
    ell = R-2*vk; s = ell/R; c = u*sz*sqrt(H); q = 1-Phi(u)
    return ell, s, c, q          # v_+=R/2, v_-=-R/2, middle atom at 0
def price(t, y, R, c):           # p_high = R/2-vk, p_low = -R/2+vk
    ell = R-2*vk
    return -ell/2 + ell*Phi((y-c)/(sz*np.sqrt(H-t)))
def Fprim(y, R, c):              # primitive of the terminal price, F(c)=0
    ell = R-2*vk
    return (R/2-vk)*(y-c) + ell*np.maximum(c-y, 0)
def hazard(z): return np.exp(-0.5*z*z-0.5*log(2*pi)-log_ndtr(z))
def simulate(sign, R, c, N, n, rng, rate=None):
    """flow of the type v=sign*R/2 (0 for middle); returns payoff, terminal flow, energy"""
    v = sign*R/2; y = np.zeros(N); pay = np.zeros(N); en = np.zeros(N)
    # time grid refined at the end
    g = 1-(1-np.linspace(0, 1, n+1))**2; g *= H
    for i in range(n):
        t, h = g[i], g[i+1]-g[i]; st = sz*sqrt(H-t); z = (y-c)/st
        p = price(t, y, R, c)
        if rate is not None: x = rate(t, y, v, p)
        elif sign > 0: x = sz*hazard(z)/sqrt(H-t)
        elif sign < 0: x = -sz*hazard(-z)/sqrt(H-t)
        else: x = np.zeros(N)
        ym = y + x*h + sz*sqrt(h)*rng.standard_normal(N)
        pm = price(t+0.5*h, 0.5*(y+ym), R, c)          # midpoint price along the step
        pay += x*h*(v-pm) - vk*np.abs(x)*h; en += x*x*h; y = ym
    return pay, y, en
rng = np.random.default_rng(20261224+PART)

# ---------------------------------------- 1. explicit equilibrium
if PART == 1:
    print("== 1. explicit equilibrium: payoffs, Bayes, impact ratio, energy")
    for R, u in [(3.0, 0.0), (4.0, 0.0), (3.0, 0.8)]:
        ell, s, c, q = params(R, u)
        Cp = ell*sz*sqrt(H)*(u*Phi(u)+phi(u)); Cm = ell*sz*sqrt(H)*(phi(u)-u*(1-Phi(u)))
        pp, yp, ep = simulate(+1, R, c, 20000, 700, rng); pm_, ym_, em_ = simulate(-1, R, c, 20000, 700, rng)
        chk(f"R={R} u={u} payoff type +", pp.mean(), Cp, 4*pp.std()/141+0.01)
        chk(f"R={R} u={u} payoff type -", pm_.mean(), Cm, 4*pm_.std()/141+0.01)
        chk(f"R={R} u={u} surplus identity", s*q*Cp+s*(1-q)*Cm, s*ell*sz*sqrt(H)*phi(u), 1e-12)
        chk(f"R={R} u={u} terminal set of type +", (yp > c).mean(), 1.0, 0.03)
        chk(f"R={R} u={u} energy type +", ep.mean(), 2*sz**2*log(1/q), 4*ep.std()/141+0.05)
        # Bayes: posterior mean given Q_H on each side equals the terminal price
        chk(f"R={R} u={u} Bayes upper", s*R/2, R/2-vk, 1e-12)
        # centred flow: total density
        chk(f"R={R} u={u} centred", s*q/q+1-s, 1.0, 1e-12)
    def rratio(u):
        return quad(lambda a: exp(u*u*np.sin(a)/(1+np.sin(a))), 0, pi/2)[0]
    chk("impact ratio at u=0 is pi/2", rratio(0), pi/2, 1e-9)
    print("   r(u) for u=0,1,2,3,4,5:", [round(rratio(u), 3) for u in range(6)])
    # direct quadrature of r and of the energy: t = sin(alpha), y on a fine grid
    al, wa = np.polynomial.legendre.leggauss(200); al = (al+1)*pi/4; wa = wa*pi/4
    zz = np.linspace(-9, 9, 6001); dz = zz[1]-zz[0]
    for u in (0.0, 0.8, 1.0, 2.0):
        c = u*sz*sqrt(H); q = 1-Phi(u); num = den = en = 0.
        for A, w in zip(al, wa):
            t = np.sin(A); jac = np.cos(A); tau = 1-t
            # integrate in z=(y-c)/sqrt(tau); the law of Q_t under silence is N(0,t)
            dens = phi((c+zz*sqrt(tau))/sqrt(t))/sqrt(t)*sqrt(tau)*dz
            num += w*jac*np.sum(phi(zz)**2/tau*dens); den += w*jac*np.sum(phi(zz)/sqrt(tau)*dens)
            en += w*jac*np.sum(hazard(zz)**2/tau*Phi(zz)/q*dens)
        chk(f"impact ratio by quadrature u={u}", num/den**2, rratio(u), 0.005*rratio(u))
        chk(f"energy of type + by quadrature u={u}", en, 2*log(1/q), 0.01*2*log(1/q))
    # variance
    for R in (2.5, 3.0, 4.0):
        D, h = R/2, R/2-vk
        V = h*D - h*h*quad(lambda t: 2/pi*np.arcsin(t), 0, 1)[0]
        chk(f"variance R={R}", V, h*D-h*h*(1-2/pi), 1e-9)
        chkle("  lower bound ell*vk/2", (R-2*vk)*vk/2, V)

# ---------------------------------------- 2. deviations
if PART == 2:
    print("== 2. deviations against the explicit price rule stay below the bound")
    R, u = 3.0, 0.0; ell, s, c, q = params(R, u); Cp = ell*phi(0)
    G0 = quad(lambda y: Fprim(y, R, c)*phi(y), -12, 12, points=[c])[0]
    grid = np.linspace(-9, 9, 3601)
    def Psi(v, b): return np.max(v*grid-Fprim(grid, R, c)-vk*np.abs(grid-b))
    for v, C in [(R/2, Cp), (-R/2, Cp), (0.0, 0.0)]:
        val = G0+quad(lambda b: Psi(v, b)*phi(b), -6, 6, limit=200, epsabs=1e-4, epsrel=1e-4)[0]
        chk(f"pointwise bound, v={v}", val, C, 3e-3)
    devs = {"constant buy 1": lambda t, y, v, p: np.ones_like(y),
            "buy 3 sgn(v-p)": lambda t, y, v, p: 3*np.sign(v-p),
            "threshold vk, gain 5": lambda t, y, v, p: 5*np.sign(v-p)*np.maximum(np.abs(v-p)-vk, 0),
            "wait to 0.9 then buy below c": lambda t, y, v, p: 15.*(t > .9)*(y < c)*np.sign(v),
            "noisy round trip": lambda t, y, v, p: 4*np.cos(12*t)*np.ones_like(y)}
    for nm, f in devs.items():
        for sg, C in ((1, Cp), (0, 0.0)):
            pay, _, _ = simulate(sg, R, c, 10000, 300, rng, f)
            chkle(f"{nm}, v={sg*R/2}", pay.mean()-4*pay.std()/sqrt(10000), C+0.005)

# ---------------------------------------- 3. waiting identity
if PART == 3:
    print("== 3. waiting identity J(x^eps)=J+eps(J-J_wait), OU fundamental, linear price rule, barrier rule")
    a, Sig, lam, k = .25, 1., .8, .1; vkk = sqrt(2*k); T = 2.0; n = 400; h = T/n; N = 100000
    def rule(e): return 4*np.sign(e)*np.maximum(np.abs(e)-.8, 0)
    def run(eps, nL, mode, seed):
        r = np.random.default_rng(seed)
        mu = sqrt(Sig/(2*a))*r.standard_normal(N); p = np.zeros(N); lL = np.zeros(N)
        alive = np.ones(N, bool); pay = np.zeros(N); rho_s = np.ones(N)
        for i in range(n):
            e = mu-p; x = rule(e); L = np.exp(lL); alive &= (L < nL)
            if mode == 'base': xx = x
            elif mode == 'wait': xx = np.where(alive, 0, x)
            else:
                rho = 1+eps-eps*L; xx = np.where(alive, x*(1+eps*L/rho), x)
            pay += h*(xx*e-vkk*np.abs(xx))
            dQ = xx*h+sqrt(h)*r.standard_normal(N)
            lL = np.where(alive, lL-x*(dQ-x*h)-.5*x*x*h, lL)
            mu += -a*mu*h+sqrt(Sig*h)*r.standard_normal(N); p += -a*p*h+lam*dQ
        return pay
    nL = 4.0; eps = 1/(2*nL)
    J0, Jw, Je = run(0, nL, 'base', 5), run(0, nL, 'wait', 6), run(eps, nL, 'tilt', 5)
    se = sqrt(Je.var()/N+((1+eps)**2)*J0.var()/N+eps**2*Jw.var()/N)
    print(f"   J={J0.mean():.4f}  J_wait={Jw.mean():.4f}  J_eps={Je.mean():.4f}  se={se:.4f}")
    chk("identity", Je.mean(), J0.mean()+eps*(J0.mean()-Jw.mean()), 4*se)
    for nL2 in (4., 16., 64.):
        w = run(0, nL2, 'wait', 7); print(f"   level n={nL2}: J_wait={w.mean():.4f} (se {w.std()/sqrt(N):.4f})")

# ---------------------------------------- 4. centred improvement
if PART == 4:
    print("== 4. centred bounded strategy, two-point static fundamental: derivative along (L^n)x tends to J")
    def centred(eps, nL, seed, M=1.0, vk4=.3, N=40000, n=150):
        r = np.random.default_rng(seed); h = 1.0/n
        A = np.ones((2, N)); B = np.ones((2, N)); J = np.zeros(N); J0 = np.zeros(N); sg = np.array([[1.], [-1.]])
        for i in range(n):
            dQ = sqrt(h)*r.standard_normal(N)
            xi0 = M*sg*np.ones((2, N)); x0 = xi0-(A*xi0).mean(0)/A.mean(0)   # base strategy, centred for the discrete weights
            y = np.minimum(1/A, nL)*x0
            xi = x0+eps*y; x = xi-(B*xi).mean(0)/B.mean(0)
            J0 += h*(A*(x0*sg-vk4*np.abs(x0))).mean(0); J += h*(B*(x*sg-vk4*np.abs(x))).mean(0)
            A = A*np.exp(x0*dQ-.5*x0**2*h); B = B*np.exp(x*dQ-.5*x**2*h)
        return J0, J, B
    for nL in (3., 10., 100.):
        for ep in (.02, .004, .0008):
            J0, J, B = centred(ep, nL, 11); d = (J-J0)/ep
            print(f"   n={nL} eps={ep}: J={J0.mean():.4f}, quotient={d.mean():.4f} (se {d.std()/sqrt(len(d)):.4f}), mean density {B.mean():.4f}")
    chk("difference quotient near J", d.mean(), J0.mean(), .03)

# ---------------------------------------- 5. Hermite direction at the Gaussian profile
if PART == 5:
    print("== 5. first-order gain of the cubic Hermite direction at the best Gaussian profile")
    H3 = lambda z: z**3-3*z; H4 = lambda z: z**4-6*z*z+3
    chk("E sgn(N)H3(N)", 2*quad(lambda z: H3(z)*phi(z), 0, 12)[0], -2*phi(0), 1e-9)
    chk("E |N|H4(N)", 2*quad(lambda z: z*H4(z)*phi(z), 0, 12)[0], -2*phi(0), 1e-9)
    k, a = .1, .25; V0 = 2.; g = (2*(2*k/pi)*V0**2)**(1/3); be = sqrt(1-2*a*g)/g; la = be*g; eta = a+la*be
    gain = 2*phi(0)*sqrt(2*k)*(1-la*be/(4*eta))
    print(f"   gamma={g:.4f} beta={be:.4f} surplus={be*g*(1-sqrt(2*k)*sqrt(2/(pi*g))):.4f} first-order gain per unit={gain:.4f}")
    chk("Gaussian surplus", be*g*(1-sqrt(2*k)*sqrt(2/(pi*g))), .4656, 1e-4)
    chkle("gain is positive", 0, gain)

print(f"part {PART}: failures {fails}"); sys.exit(fails > 0)
