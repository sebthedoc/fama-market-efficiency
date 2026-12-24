"""Symbolic checks for r6_linear_loading.tex (sympy).
 (1) Gaussian moment closure => forward ODEs of Lemma (Gaussian Feynman-Kac), step 3.
 (2) mean with gauge: M = n + gamma Z solves the filter equation.
 (3) componentwise Zakai/Kushner identity: drift of lambda*phi equals L^*(lambda*phi).
 (4) likelihood-ratio weight: d lambda = lambda (m^xi - m) c dBbar (drift vanishes).
"""
import sympy as sp
ok = True
def check(name, expr):
    global ok
    z = sp.simplify(expr)
    print(f"{name}: {'PASS' if z == 0 else 'FAIL ' + str(z)}")
    ok &= (z == 0)

# (1) moment closure
c, n, g, a, d, l, al, S = sp.symbols('c n gamma a d ell alpha S', real=True)
x = sp.symbols('x', real=True)
dens = sp.exp(-(x-n)**2/(2*g))/sp.sqrt(2*sp.pi*g)
gp = sp.symbols('gp', positive=True)
def mom(k):  # Gaussian moments E x^k for N(n, gamma)
    return {0: 1, 1: n, 2: n**2+g, 3: n**3+3*n*g, 4: n**4+6*n**2*g+3*g**2}[k]
def nu(poly):  # c * E[poly(x)]
    p = sp.Poly(sp.expand(poly), x)
    return c*sum(co*mom(k) for (k,), co in p.terms())
V = l*x - al*x**2/2
rhs = [nu(V*x**k + k*x**(k-1)*(-a*x+d) + sp.Rational(k*(k-1), 2)*S*x**(k-2)) if k else nu(V) for k in range(3)]
cdot = rhs[0]
ndot = sp.simplify((rhs[1] - cdot*n)/c)
gdot = sp.simplify((rhs[2] - cdot*(n**2+g))/c - 2*n*ndot)
check("c'/c = ell n - alpha (n^2+gamma)/2", cdot/c - (l*n - al*(n**2+g)/2))
check("n' = -a n + d + gamma(ell - alpha n)", ndot - (-a*n + d + g*(l - al*n)))
check("gamma' = S - 2 a gamma - alpha gamma^2", gdot - (S - 2*a*g - al*g**2))

# (2) M = n + gamma Z ; d = -S Z, ell = a Z - kappa ; dZ treated as a formal differential
Z, kap, dZ = sp.symbols('Z kappa dZ', real=True)
ndot2 = (-a*n + d + g*(l - al*n)).subs({d: -S*Z, l: a*Z - kap})
gdot2 = S - 2*a*g - al*g**2
M = n + g*Z
dM_dt = ndot2 + Z*gdot2          # + gamma dZ
target_dt = -a*M - g*(kap + al*M)  # filter: dM = -aM dt + gamma (dZ - kappa dt - alpha M dt)
check("M = n + gamma Z solves the filter equation", dM_dt - target_dt)

# (3) drift of lambda * phi_gamma(x - m_xi)
m, mx, lam = sp.symbols('m m_xi lambda', real=True)
phi = sp.exp(-(x-mx)**2/(2*g))/sp.sqrt(2*sp.pi*g)
phi_x, phi_xx = sp.diff(phi, x), sp.diff(phi, x, 2)
# d m_xi = [-a m_xi + gamma alpha (m - m_xi)] dt + gamma c dBbar ; d gamma = (S - 2a gamma - alpha gamma^2) dt
drift_phi = sp.diff(phi, mx)*(-a*mx + g*al*(m-mx)) + sp.diff(phi, g)*(S - 2*a*g - al*g**2) + sp.Rational(1,2)*sp.diff(phi, mx, 2)*g**2*al
diff_phi = sp.diff(phi, mx)*g            # times c dBbar
# d lambda = lambda (m_xi - m) c dBbar
drift_tot = lam*drift_phi + lam*(mx-m)*diff_phi*al
Lstar = sp.diff(a*x*lam*phi, x) + S/2*lam*phi_xx
check("drift of lambda*phi = L^*(lambda*phi)", drift_tot - Lstar)
check("diffusion of lambda*phi = lambda*phi*(x-m)", lam*diff_phi + lam*(mx-m)*phi - lam*phi*(x-m))

# (4) lambda = E/D with dE/E = xi Psi c dBbar + xi xihat Psi^2 alpha dt, dD/D = xihat Psi c dBbar + xihat^2 Psi^2 alpha dt
xi, xh, Psi = sp.symbols('xi xihat Psi', real=True)
drift_lam = xi*xh*Psi**2*al - xh**2*Psi**2*al + (xh*Psi)**2*al - (xi*Psi)*(xh*Psi)*al
check("drift of lambda = E/D vanishes", drift_lam)
# A identity: Psi dZ - Psi c.(c m0 + e) dt  vs  d(Psi Z) + Psi (aZ - kappa - alpha n0) dt, m0 = n0 + gamma Z
n0 = sp.symbols('n0', real=True)
lhs = -Psi*(al*(n0+g*Z) + kap)                       # dt part of int Psi c.(dY-(c m0+e)dt), minus Psi dZ
rhs_ = -(a+al*g)*Psi*Z + Psi*(a*Z - kap - al*n0)     # dt part of d(Psi Z) + ..., minus Psi dZ
check("A_t = Psi_t Z_t + int Psi (aZ - kappa - alpha n0)", lhs - rhs_)
print("ALL SYMBOLIC CHECKS PASS" if ok else "SOME CHECK FAILED")
raise SystemExit(0 if ok else 1)
