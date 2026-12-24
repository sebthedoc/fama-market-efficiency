"""Floating-point checks for the module on the causal converse (labels cc:).
Nothing here is interval-certified; the proofs do not depend on this file."""
import numpy as np
from numpy.linalg import inv, slogdet, eigvalsh, norm
from scipy.linalg import expm, sqrtm, solve_continuous_are
from scipy.optimize import minimize, brentq
nbad = 0
def chk(name, ok):
    global nbad
    nbad += (not ok); print("   ok  " if ok else "   FAIL", name)
rng = np.random.default_rng(20261224)
ld = lambda M: slogdet(M)[1]
sym = lambda M: (M + M.T) / 2
def randpd(d, lo=.05): G = rng.normal(size=(d, d)); return G @ G.T / d + lo * np.eye(d)

def Qint(F, S, dl):  # int_0^dl e^{Fu} S e^{F'u} du (Van Loan)
    d = len(F); E = expm(np.block([[-F, S], [np.zeros((d, d)), F.T]]) * dl)
    return sym(E[d:, d:].T @ E[:d, d:])
def phi(F, BB, dl, P):
    Fd = expm(F * dl); return .5 * (ld(Fd @ P @ Fd.T + Qint(F, BB, dl)) - ld(P))
def f(F, BB, P): return np.trace(F) + .5 * np.trace(BB @ inv(P))

print("1. one-step function: convexity, monotonicity, small-step limit (singular BB', unstable F)")
bad = 0; worst = np.inf
for _ in range(4000):
    d = rng.integers(2, 5); F = rng.normal(size=(d, d)); b = rng.normal(size=(d, 1)); BB = b @ b.T
    P, R = randpd(d), randpd(d); t = rng.uniform()
    g = lambda M: phi(F, BB, .5, M)
    gap = t*g(P) + (1-t)*g(R) - g(t*P + (1-t)*R); worst = min(worst, gap)
    bad += gap < -1e-9 or g(P + R) > g(P) + 1e-9
print("   violations", bad, "of 4000; least convexity gap %.2e" % worst)
chk("convex and nonincreasing on 4000 draws", bad == 0)
F = np.array([[.3, 1.], [0, -.5]]); BB = np.array([[0, 0], [0, 1.]]); P = np.array([[1, .2], [.2, .7]])
for dl in (.1, .01, .001): print("   step %-6g phi/step %.6f   limit %.6f" % (dl, phi(F, BB, dl, P)/dl, f(F, BB, P)))

print("2. converse against periodic linear sensors (time-averaged error, no stationarity)")
def periodic(F, BB, C0, C1s, per=2., n=4000):
    d = len(F); dt = per/n; P = np.eye(d); 
    for cyc in range(14):
        aP = np.zeros((d, d)); r = 0.
        for k in range(n):
            C = C1s[int(k*len(C1s)/n)]; S = C.T @ C + C0.T @ C0
            g = lambda P: F @ P + P @ F.T + BB - P @ S @ P
            k1 = g(P); k2 = g(P + dt/2*k1); Pm = P + dt/2*k1
            aP += Pm*dt/per; r += .5*np.trace(S @ Pm)*dt/per; P = sym(P + dt*k2)
    return r, aP
worst1 = worst2 = np.inf
for _ in range(10):
    F = rng.normal(size=(2, 2)) * .7; b = rng.normal(size=(2, 1)); BB = b @ b.T; C0 = .5*np.eye(2)
    r, aP = periodic(F, BB, C0, [rng.normal(size=(1, 2))*s for s in (.3, 2.)])
    worst1 = min(worst1, r - f(F, BB, aP))
    worst2 = min(worst2, eigvalsh(F@aP + aP@F.T + BB - aP@C0.T@C0@aP)[0])
print("   least slack in rate %.4f, least eigenvalue of L_0(P) %.1e (both >= 0 up to the transient)" % (worst1, worst2))
chk("periodic sensors obey the converse", worst1 > -1e-6 and worst2 > -1e-5)

print("3. a non-Gaussian reproduction: dY = c sign(X)dt + dV, dX = -X dt + dW, grid filter")
def signsensor(c, T=400., dt=2e-3, n=161, L=3.6):
    x = np.linspace(-L, L, n); m, v = np.exp(-dt), (1-np.exp(-2*dt))/2
    K = np.exp(-(x[None, :] - m*x[:, None])**2/(2*v)); K /= K.sum(1, keepdims=True)
    s = np.sign(x); p = np.exp(-x**2); p /= p.sum(); X = rng.normal()*np.sqrt(.5); a = np.zeros(3); N = int(T/dt); burn = N//20
    z1, z2 = rng.normal(size=N), rng.normal(size=N)
    for k in range(N):
        X = m*X + np.sqrt(v)*z1[k]; dY = c*np.sign(X)*dt + np.sqrt(dt)*z2[k]
        p = p @ K; p *= np.exp(c*s*dY); p /= p.sum()
        if k >= burn: sb = p @ s; mu = p @ x; a += (.5*c*c*(1-sb*sb), p @ x**2 - mu*mu, 1)
    return a[0]/a[2], a[1]/a[2]
for c in (1., 2.):
    r, V = signsensor(c); print("   c=%g rate %.3f  error %.4f  bound 1/(2V)-1 = %.3f" % (c, r, V, .5/V - 1))
    chk("rate above the bound", r > .5/V - 1)

print("4. Law II, diagonal example: Sigma=I, A=diag(1/4,4), rho=0, kappa=1")
a, s2, k = 4.25, 4., 1.; w = s2/(a + np.sqrt(a*a + k*s2))
p1 = (-.625 + np.sqrt(.625**2 + 4))/2; ws = p1 + .125
print("   previous floor %.6f  exact floor %.6f  ratio %.4f  D_c=0.25" % (w, ws, ws/w))
print("   residual psi-2a-kappa v: %.1e;  kappa_c = %.1f" % (1/p1 + 8 - 8.5 - ws, (s2 - 2*a*.25)/.25**2))
print("   kappa=0: previous %.6f exact %.6f" % (s2/(2*a), 2.125))
chk("printed 0.4471, 0.8602, 1.92", (round(w, 4), round(ws, 4), round(ws/w, 2)) == (.4471, .8602, 1.92))
chk("root equation", abs(1/p1 + 8 - 8.5 - ws) < 1e-12)

print("5. Law II, correlated example: A=diag(0.3,4), Sigma=[[1,.6],[.6,1]], rho=0.5, Qbar/sz^2=0.5")
A = np.diag([.3, 4.]); S = np.array([[1, .6], [.6, 1.]]); rho, q = .5, .5; kap = rho + q; I = np.eye(2)
Lr = lambda P: S - A@P - P@A.T - rho*P@P
def psi(D):
    mk = lambda z: np.array([[z[0], z[1]], [z[1], D - z[0]]]); best = None
    cons = [{'type': 'ineq', 'fun': lambda z: np.linalg.det(Lr(mk(z)))}, {'type': 'ineq', 'fun': lambda z: np.trace(Lr(mk(z)))},
            {'type': 'ineq', 'fun': lambda z: np.linalg.det(mk(z)) - 1e-6}]
    for x0 in (.5, .7, .85, .93):
        r = minimize(lambda z: np.trace(S @ inv(mk(z))), [x0*D, .05*D], constraints=cons, method='SLSQP', options=dict(ftol=1e-14, maxiter=500))
        P = mk(r.x)
        if eigvalsh(P)[0] > 0 and eigvalsh(Lr(P))[0] > -1e-7 and (best is None or r.fun < best[0]): best = (r.fun, P)
    return best
s = np.trace(sqrtm(S).real); a = np.trace(A); w = s*s/(a + np.sqrt(a*a + kap*s*s))
Si = inv(sqrtm(S).real); b = eigvalsh(Si@A + A.T@Si)[-1]; Dc = 2*s/(b + np.sqrt(b*b + 4*rho))
Ppub = solve_continuous_are(-A.T, np.sqrt(rho)*I, S, I); print("   public-only error %.6f, D_c %.6f, kappa_c %.3f" % (np.trace(Ppub), Dc, (s*s - 2*a*Dc)/Dc**2))
ws = brentq(lambda D: psi(D)[0] - 2*a - kap*D, w, np.trace(Ppub)*(1-1e-9), xtol=1e-11); val, P = psi(ws)
print("   previous floor %.6f  exact floor %.6f  ratio %.4f" % (w, ws, ws/w)); print("   P* =", np.round(P, 6).tolist(), " eig L_rho(P*) =", eigvalsh(Lr(P)))
ev, U = np.linalg.eigh(Lr(P)); n0 = U[:, :1]; M0 = n0@n0.T   # dual certificate: M = m n n', eta >= 0
lhs = (inv(P)@S@inv(P)); G = A.T@M0 + M0@A + rho*(M0@P + P@M0)
co, *_ = np.linalg.lstsq(np.c_[I.ravel(), G.ravel()], lhs.ravel(), rcond=None)
print("   dual certificate: eta %.4f, m %.4f, stationarity residual %.1e" % (co[0], co[1], norm(co[0]*I + co[1]*G - lhs)))
chk("printed 0.4000, 0.8416", (round(w, 4), round(ws, 4)) == (.4, .8416))
chk("dual certificate", co[0] >= 0 and co[1] >= 0 and norm(co[0]*I + co[1]*G - lhs) < 1e-4)
C2 = inv(P)@Lr(P)@inv(P); lam, V = np.linalg.eigh(sym(C2)); C1 = np.sqrt(max(lam[-1], 0))*V[:, -1:].T
R = Lr(P) - P@C1.T@C1@P; print("   one order direction C1 =", np.round(C1, 5).tolist(), " Riccati residual %.1e" % norm(R))
chk("Riccati residual", norm(R) < 1e-7)
print("   capacity used E|x|^2/sz^2 = %.6f, allowed Qbar tr P/sz^2 = %.6f" % (np.trace(C1@P@C1.T), q*np.trace(P)))
Pk = 2*np.eye(2)
for _ in range(60000): Pk = Pk + 1e-3*(Lr(Pk) - Pk@C1.T@C1@Pk)
print("   filter started at 2I converges to trace %.6f" % np.trace(Pk))
chk("filter converges to the floor", abs(np.trace(Pk) - ws) < 1e-6)
Piso = solve_continuous_are(-A.T, np.sqrt(kap)*I, S, I); print("   isotropic response x = T(mu - p), same Qbar: error %.6f" % np.trace(Piso))
print("   table: Qbar/sz^2, previous, exact")
for qq in (0., .25, .5, 1, 2, 5, 10, 20, 50):
    kk = rho + qq; w = s*s/(a + np.sqrt(a*a + kk*s*s)); top = np.trace(Ppub)
    ws = top if qq == 0 else (w if w <= Dc else brentq(lambda D: psi(D)[0] - 2*a - kk*D, w, top*(1-1e-9), xtol=1e-10)); print("   %5g  %.6f  %.6f  ratio %.4f" % (qq, w, ws, ws/w))

print("6. kappa = 0: psi_0 is constant beyond tr P_0, so only the least root is a floor (diagonal example)")
pc = np.array([2., .125])
def psi0(v):
    if v >= pc.sum(): return (1/pc).sum()
    th = brentq(lambda th: np.minimum(th, pc).sum() - v, 0, 3); return (1/np.minimum(th, pc)).sum()
print("   " + "  ".join("psi_0(%.3f)-2a=%.4f" % (v, psi0(v) - 8.5) for v in (1., 2., 2.125, 3., 5.)))

print("7. attaining sensor from other initial covariances (unstable A, singular BB', public record)")
A7 = np.array([[.3, 1.], [0, -.5]]); B7 = np.array([[0, 0], [0, 1.]]); C0 = np.array([[.4, 0]])
Cs = np.array([[.4, 0], [1.2, .3]])
P7 = solve_continuous_are(A7.T, Cs.T, B7, np.eye(2)); L7 = A7@P7 + P7@A7.T + B7 - P7@C0.T@C0@P7
S7 = inv(P7)@L7@inv(P7) + C0.T@C0; print("   least eigenvalue of L(P) %.2e; r(P) = %.6f" % (eigvalsh(sym(L7))[0], f(A7, B7, P7)))
for z in (0., 1., 30.):
    Pk = z*np.eye(2); g = lambda P: A7@P + P@A7.T + B7 - P@S7@P; h = 5e-4
    for _ in range(80000): k1 = g(Pk); Pk = sym(Pk + h*g(Pk + h/2*k1))
    print("   start %4g I: distance to P %.1e, rate %.6f" % (z, norm(Pk - P7), .5*np.trace(S7@Pk)))
    chk("same limit from every start", norm(Pk - P7) < 1e-8)

print("failures", nbad)
raise SystemExit(1 if nbad else 0)
