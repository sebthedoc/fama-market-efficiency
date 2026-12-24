"""Floating-point checks for the section on existence under a ceiling. No proof depends on them.
A: failure of weak continuity of the price (stored exact value).
B: binomial game: equilibrium by averaged best replies, exploitability, shadow-price identity,
   form of the best reply, error floor.
C: fine digits of the flow as a lottery: size of E[Lambda D] as the digit width falls.D: finite-rank approximation of the filter with labels that depend on the past noise.
E: entropy bound for clipped functions.
Usage: verify_existence_ceiling.py [parts], for example "A", "B1", "CDE"; default all. Parts are independent."""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys
import numpy as np
a, Sig, sz, vk = 0.25, 1.0, 1.0, np.sqrt(0.2)
fails = 0
def check(name, ok, info=""):
    global fails
    fails += (not ok)
    print(f"[{'ok' if ok else 'FAIL'}] {name} {info}")


def part_A(M=1.5):
    rng = np.random.default_rng(20261224)
    print("A. weak limit of prices against price of the weak limit")
    # mu0 = 0, t1 = 1, t = 2, rate M sign(mu_{t1}) on half of the fine cells
    t1, t = 1.0, 2.0
    v1 = Sig * (1 - np.exp(-2 * a * t1)) / (2 * a)
    y = np.linspace(-6, 6, 2401)                    # flow since t1
    w = np.exp(-y**2 / (2 * sz**2 * (t - t1))); w /= w.sum()
    m = np.exp(-M**2 * (t - t1) / (2 * sz**2)) * np.cosh(M * y / sz**2)
    pb = np.exp(-a * (t - t1)) * np.sqrt(2 * v1 / np.pi) * np.tanh(M * y / sz**2)
    lim, own = 0.5 * pb, m * pb / (m + 1)
    gap = np.sqrt((w * (lim - own)**2).sum())
    print(f"   L2 distance {gap:.4f}, L2 norm of the price of the limit {np.sqrt((w*own**2).sum()):.4f}")
    check("mean of m equals one", abs((w * m).sum() - 1) < 1e-3)
    # simulation of m and p^b
    Z = rng.standard_normal((2, 400000)); mu1 = np.sqrt(v1) * Z[0]
    x = M * np.sign(mu1); b = x * (t - t1) + sz * np.sqrt(t - t1) * Z[1]
    mut = np.exp(-a * (t - t1)) * mu1
    for lo, hi in ((-1, -.8), (.5, .7), (2, 2.2)):
        s = (b > lo) & (b < hi); c = b[s]
        pred = np.exp(-a * (t - t1)) * np.sqrt(2 * v1 / np.pi) * np.tanh(M * c / sz**2)
        d = mut[s] - pred
        check(f"p^b formula on [{lo},{hi}]", abs(d.mean()) < 4 * d.std() / np.sqrt(s.sum()), f"diff {d.mean():+.4f}")
    check("prices do not converge to the price of the limit", gap > 0.01)

def part_B(which=(0, 1, 2)):
    rng = np.random.default_rng(20261224)
    print("B. binomial game")
    def binomial(N, M, H=1.0, K=61, iters=4000):
        h = H / N; eps = np.sqrt(h) / sz
        assert M * eps < 1
        grid = np.linspace(-4.5, 4.5, K)
        P = np.exp(-(grid[None] - np.exp(-a*h)*grid[:, None])**2 / (2*Sig*(1-np.exp(-2*a*h))/(2*a)))
        P /= P.sum(1, keepdims=True)
        g0 = np.exp(-grid**2 / 2); g0 /= g0.sum()     # Var mu_0 = 1
        G = [g0]
        for _ in range(N): G.append(G[-1] @ P)
        # u[k][hist, m] = E^R[Lambda_k ; mu_k = m | xi], history bits; n[k] = same with x_k
        def forward(n):
            u = [g0[None].copy()]
            for k in range(N):
                up = (u[k] + eps*n[k]) @ P; dn = (u[k] - eps*n[k]) @ P
                u.append(np.stack([up, dn], 1).reshape(-1, K))
            return u
        def price(u): return [(u[k] @ grid) / u[k].sum(1) for k in range(N)]
        def best(p):
            V = np.zeros((2**N, K)); X = [None]*N; g = [None]*N; Y = [None]*N
            for k in range(N-1, -1, -1):
                W = (V @ P.T).reshape(-1, 2, K)
                Y[k] = grid[None] - p[k][:, None] + (W[:, 0]-W[:, 1]) / (2*sz*np.sqrt(h))
                g[k] = np.maximum(np.abs(Y[k]) - vk, 0)
                X[k] = M*np.sign(Y[k])*(np.abs(Y[k]) > vk)
                V = W.mean(1) + h*M*g[k]
            return V, X, g, Y
        def payoff(n, p):
            return h*sum((n[k]*(grid[None]-p[k][:, None]) - vk*np.abs(n[k])).sum()/2**k for k in range(N))
        def flows(X):
            u = [g0[None].copy()]; n = []
            for k in range(N):
                n.append(u[k]*X[k])
                up = (u[k]+eps*n[k]) @ P; dn = (u[k]-eps*n[k]) @ P
                u.append(np.stack([up, dn], 1).reshape(-1, K))
            return n
        n = [np.zeros((2**k, K)) for k in range(N)]; out = []
        for it in range(1, iters+1):
            p = price(forward(n)); V, X, g, Y = best(p); nb = flows(X)
            if it in (1, 10, 100, 1000, iters):
                J, Jb = payoff(n, p), (V[0]*g0).sum(); out.append((it, J, Jb-J))
            if it < iters: n = [n[k] + 2/(it+2)*(nb[k]-n[k]) for k in range(N)]
        u = forward(n); p = price(u)
        # identity J_BR = M h sum E^R g, exact payoff of best reply
        shadow = M*h*sum((g[k]*G[k][None]).sum()/2**k for k in range(N))
        Jb = payoff(nb, p)
        x = [n[k]/u[k] for k in range(N)]
        # weight, under the equilibrium law, of histories where the rate is off the best-reply form
        wrong = h*sum((u[k]*(np.abs(x[k]-X[k]) > 0.1*M)*(np.abs(np.abs(Y[k])-vk) > 0.05)).sum()/2**k for k in range(N))/H
        bind = h*sum((G[k][None]*(np.abs(X[k]) == M)).sum()/2**k for k in range(N))
        bindP = h*sum((u[k]*(np.abs(x[k]) > 0.99*M)).sum()/2**k for k in range(N))
        err = [((u[k]*(grid[None]-p[k][:, None])**2).sum()/2**k) for k in range(N)]
        E = h*sum((G[k][None]*(grid[None]-p[k][:, None])**2).sum()/2**k for k in range(N))
        # discrete floor: each signal removes at most c = h M^2/sz^2/(1-h M^2/sz^2) of the variance
        c = h*M**2/sz**2/(1-h*M**2/sz**2); f = [1.0]
        r2 = np.exp(-2*a*h); s2 = Sig*(1-r2)/(2*a)
        for _ in range(N-1): f.append(r2*f[-1]*(1-c)+s2)
        return out, shadow, Jb, wrong, bind, bindP, np.array(err), np.array(f), E
    for N, M in [((6, 1.0), (10, 1.0), (10, 2.0))[i] for i in which]:
        out, sh, Jb, wrong, bind, bindP, err, f, E = binomial(N, M)
        print(f"   N={N} M={M}: " + "; ".join(f"it {i}: J {J:.5f} gain {d:.1e}" for i, J, d in out))
        check("gain of a deviation small", out[-1][2] < 2e-3*out[-1][1], f"{out[-1][2]:.2e}")
        check("J of best reply = M E^R int g", abs(sh-Jb) < 1e-10, f"{sh:.6f} {Jb:.6f}")
        check("rate has the best-reply form except on small weight", wrong < 0.02, f"weight {wrong:.4f}")
        low = Jb**2/(6*M**2*E)*np.exp(-6*M**2/sz**2)
        print(f"   measure of ceiling binding: silent law {bind:.3f} (bound {low:.1e}), own law {bindP:.3f}")
        check("binding measure above the bound", bind > low)
        check("error above the floor", (err >= f-1e-3).all(), f"last {err[-1]:.4f} floor {f[-1]:.4f}")

def part_C(M=1.5):
    rng = np.random.default_rng(20261224)
    print("C. fine digits as a lottery")
    # D(q,u) = (1+tanh q) cos(2 pi u); Lambda = density of constant drift M up to t=1; q = Q_1
    q = np.linspace(-8, 8, 1600001); dq = q[1]-q[0]
    L = np.exp(M*q/sz**2 - M**2/(2*sz**2))*np.exp(-q**2/2)/np.sqrt(2*np.pi)
    prev = None
    for d in (4.0, 2.0, 1.0, 0.5):
        val = abs((L*(1+np.tanh(q))*np.cos(2*np.pi*q/d)).sum()*dq)
        print(f"   delta={d}: |E[Lambda D]| = {val:.3e}")
        prev = val
    check("vanishes with delta", prev < 1e-6)

def part_D():
    rng = np.random.default_rng(20261224)
    print("D. finite-rank approximation of the filter, labels depending on the past noise")
    from numpy.polynomial.hermite_e import hermeval
    from math import factorial
    Nst, npath, M1, var0 = 256, 300, 1.0, 1.0
    hh = 1.0/Nst; xg, wg = np.polynomial.hermite_e.hermegauss(40); wg = wg/wg.sum()
    modes = np.array([hermeval(xg, np.eye(40)[i])/np.sqrt(float(factorial(i))) for i in range(40)])  # orthonormal
    var = lambda s: var0*np.exp(-2*a*s) + Sig*(1-np.exp(-2*a*s))/(2*a)
    rho = lambda s, t: np.sqrt(var(s)/var(t))*np.exp(-a*(t-s))
    xi = rng.choice([-1., 1.], size=(npath, Nst))
    walk = np.concatenate([np.zeros((npath, 1)), np.cumsum(xi, 1)*np.sqrt(hh)], 1)
    # smooth label a(m) = M tanh(2 z + 3 sin(6 walk)), z the standardised fundamental: depends on past noise
    def labels(k): return M1*np.tanh(2*xg[None] + 3*np.sin(6*walk[:, k])[:, None])
    A = [labels(k) for k in range(Nst)]
    def step_matrix(k): return np.einsum('pm,im,jm,m->pij', A[k], modes[:30], modes[:30], wg)
    F = [step_matrix(k) for k in range(Nst)]
    c = np.zeros((npath, 30)); c[:, 0] = 1; exact = [c]           # coefficients of v_t
    for k in range(Nst):
        c = (c + np.sqrt(hh)/sz*xi[:, k, None]*np.einsum('pij,pj->pi', F[k], c))*rho(k*hh, (k+1)*hh)**np.arange(30)
        exact.append(c)
    res = []
    for cells in (8, 16, 32, 64, 128):
        n = 10; L = Nst//cells; inc = np.zeros((cells, npath, n)); cc = []
        for J in range(cells):
            coef = np.zeros((npath, n)); coef[:, 0] = 1
            for I in range(1, J-1):                               # not first, not neighbour, not same
                coef += rho(I/cells, J/cells)**np.arange(n)*inc[I]
            cc.append(coef)
            for k in range(J*L, (J+1)*L):
                inc[J] += np.sqrt(hh)/sz*xi[:, k, None]*np.einsum('pij,pj->pi', F[k][:, :n, :n], coef)
        J = cells-1; e = exact[J*L]; d = e.copy(); d[:, :n] -= cc[J]
        res.append(np.sqrt((d**2).sum(1).mean())); print(f"   cells {cells}: rms error {res[-1]:.4f} (rms of v-1: {np.sqrt(((e-np.eye(30)[0])**2).sum(1).mean()):.4f})")
    check("error decreases with the cells", all(res[i+1] < res[i] for i in range(4)))
    # the failing step of the kernel approximation: eps*sum|dB_j| * N with eps = n^{-1/2}
    for n in (64, 1024):
        dB = rng.standard_normal((20000, n))*np.sqrt(.5/n) if n < 100 else rng.standard_normal((4000, n))*np.sqrt(.5/n)
        I2 = n**-.5*np.abs(dB).sum(1)*rng.standard_normal(len(dB))*np.sqrt(.5)
        print(f"   kernel of size {n**-.5:.4f}: rms of the double integral {np.sqrt((I2**2).mean()):.3f}, formula {np.sqrt((.5+(n-1)/np.pi)/(2*n)):.3f}")

def part_E():
    rng = np.random.default_rng(20261224)
    print("E. truncated linear rule: centring correction in a one-period check of the entropy bound")
    # |E_nu f| <= b sqrt(2 g H(nu|N(0,g))) for f = b clip_K, nu an exponential tilt
    gz = np.linspace(-10, 10, 20001); g0 = np.exp(-gz**2/2); g0 /= g0.sum()
    ok = True
    for K in (.5, 1, 2, 5):
        for th in (.1, .5, 1, 2):
            f = np.clip(gz, -K, K); nu = g0*np.exp(th*f); nu /= nu.sum()
            ok &= (nu*f).sum() <= np.sqrt(2*(nu*np.log(nu/g0)).sum()) + 1e-9
    check("entropy bound for clipped functions", bool(ok))

arg = sys.argv[1] if len(sys.argv) > 1 else "ABCDE"
if arg in ("B0", "B1", "B2"):
    part_B((int(arg[1]),))
else:
    for ch in arg: globals()["part_" + ch]()
print("failures:", fails)
