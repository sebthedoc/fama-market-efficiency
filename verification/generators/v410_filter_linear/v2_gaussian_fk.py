"""Check of the Gaussian Feynman-Kac lemma with a rough gauge path Z.
Left side: exact Gaussian linear algebra for the Euler-discretised functional
   G = exp( X_t Z_t + a int Z X ds - sqrt(S) int Z dw - int kappa X ds - (1/2) int alpha X^2 ds ).
Right side: the forward ODEs (gamma, Psi, n0, A, B, C0) of the lemma.
alpha has an integrable singularity (not bounded), Z is a fixed Brownian sample path.
"""
import numpy as np
rng = np.random.default_rng(20261223)
a, S, v0, t = 0.7, 0.9, 0.35, 1.0
NF = 25600
sf = np.linspace(0, t, NF+1)
Zf = np.concatenate([[0.0], np.cumsum(rng.normal(0, np.sqrt(t/NF), NF))]) * 1.3
def alpha_cellavg(lo, hi):   # alpha(s) = 1.5 + cos(5s) + 0.4 s^{-1/2}  (>= 0.5, in L^1, unbounded)
    return (1.5*(hi-lo) + (np.sin(5*hi)-np.sin(5*lo))/5 + 0.8*(np.sqrt(hi)-np.sqrt(lo)))/(hi-lo)
def kappa(s): return 0.8*np.sin(3*s) - 0.5

def ode():
    al = alpha_cellavg(sf[:-1], sf[1:]); h = t/NF
    y = np.array([v0, 1.0, 0.0, 0.0, 0.0, 0.0])  # gamma, Psi, n0, intA, B, intC
    def f(y, Z, alk, s):
        g, P, n, IA, B, IC = y
        l = a*Z - kappa(s)
        return np.array([S - 2*a*g - alk*g*g, -(a+alk*g)*P, -a*n - S*Z + g*(l - alk*n),
                         (l - alk*n)*P, alk*P*P, l*n - 0.5*alk*(n*n+g) + 0.5*S*Z*Z])
    for k in range(NF):
        Z0, Z1 = Zf[k], Zf[k+1]; Zm = 0.5*(Z0+Z1); s0 = sf[k]
        k1 = f(y, Z0, al[k], s0); k2 = f(y+0.5*h*k1, Zm, al[k], s0+h/2)
        k3 = f(y+0.5*h*k2, Zm, al[k], s0+h/2); k4 = f(y+h*k3, Z1, al[k], s0+h)
        y = y + h*(k1+2*k2+2*k3+k4)/6
    g, P, n, IA, B, IC = y; Zt = Zf[-1]
    return dict(gamma=g, Psi=P, M0=n+g*Zt, A=P*Zt+IA, B=B, logC0=IC+n*Zt+0.5*g*Zt*Zt)

def discrete(N, x0):
    step = NF//N; D = t/N; s = sf[::step]; Z = Zf[::step]
    q = np.zeros(N+1); q[:N] = alpha_cellavg(s[:-1], s[1:])*D
    lin = np.zeros(N+1); lin[:N] = (a*Z[:N] - kappa(s[:N]))*D; lin[N] = Z[N]
    u = (1-a*D)**np.arange(N+1)
    sc = np.full(N+1, np.sqrt(S*D)); sc[0] = np.sqrt(v0)
    K = np.arange(N+1)[:, None] - np.arange(N+1)[None, :]
    L = np.where(K >= 0, (1-a*D)**np.clip(K, 0, None), 0.0)*sc[None, :]
    r = np.zeros(N+1); r[1:] = -np.sqrt(S*D)*Z[:N]
    P = np.eye(N+1) + L.T @ (q[:, None]*L)
    b = L.T @ lin + r - x0*(L.T @ (q*u))
    Pib = np.linalg.solve(P, b)
    logC = x0*(lin @ u) - 0.5*x0**2*(u @ (q*u)) + 0.5*b @ Pib - 0.5*np.linalg.slogdet(P)[1]
    mean = x0*u[N] + L[N] @ Pib
    var = L[N] @ np.linalg.solve(P, L[N])
    return mean, var, logC

R = ode()
print("ODE side:", {k: round(float(v), 6) for k, v in R.items()})
print(f"{'N':>6} {'|var-gamma|':>12} {'|mean0-M0|':>12} {'|dmean-Psi|':>12} {'|logC0 err|':>12} {'|A err|':>10} {'|B err|':>10}")
last = None
for N in (100, 200, 400, 800, 1600, 3200):
    m0, v, c0 = discrete(N, 0.0); m1, _, c1 = discrete(N, 1.0); m2, _, c2 = discrete(N, -1.0)
    A = 0.5*(c1-c2); B = -(c1+c2-2*c0)
    errs = [abs(v-R['gamma']), abs(m0-R['M0']), abs(m1-m0-R['Psi']), abs(c0-R['logC0']), abs(A-R['A']), abs(B-R['B'])]
    print(f"{N:>6} " + " ".join(f"{e:12.3e}" for e in errs[:4]) + " " + " ".join(f"{e:10.3e}" for e in errs[4:]))
    last = errs
print("PASS" if max(last) < 2e-2 else "FAIL", "(max error at N=3200: %.3e)" % max(last))
raise SystemExit(0 if max(last) < 2e-2 else 1)
