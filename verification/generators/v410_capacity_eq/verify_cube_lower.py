"""Checks for module ck (lower bound on the error of every profile). Floating point, deterministic.
Usage: python3 verify_cube_lower.py > verify_cube_lower.out"""
import math
import numpy as np

fails = 0
def check(name, ok, info=""):
    global fails
    fails += (not ok)
    print(("ok   " if ok else "FAIL ") + name + ("  " + info if info else ""))

# 1. barrier function: phi'' = (b^2-y^2)_+ / Sigma
def phi(y, be, Si):
    y = np.abs(y)
    ins = (be**2*y**2/2 - y**4/12)/Si
    out = (be**4*5/12)/Si + 2*be**3/(3*Si)*(y-be)
    return np.where(y <= be, ins, out)
def dphi(y, be, Si):
    s = np.sign(y); y = np.abs(y)
    return s*np.where(y <= be, be**2*y - y**3/3, 2*be**3/3)/Si
y = np.linspace(-6, 6, 4001)
ok = True
for be in (0.3, 1.0, 2.5):
    Si = 0.7; h = 1e-4
    ok &= np.max(np.abs((phi(y+h,be,Si)-phi(y-h,be,Si))/(2*h)-dphi(y,be,Si))) < 1e-6
    d2 = (dphi(y+h,be,Si)-dphi(y-h,be,Si))/(2*h)
    ok &= np.max(np.abs(d2-np.maximum(be**2-y**2,0)/Si)) < 1e-2
    ok &= np.all(np.abs(dphi(y,be,Si)) <= 2*be**3/(3*Si)+1e-12)
    ok &= np.all(y*dphi(y,be,Si) <= be**2*y**2/Si+1e-12)
    ok &= np.all(phi(y,be,Si) <= be**2*y**2/(2*Si)+1e-12)
check("barrier function: derivatives and the three bounds", bool(ok))

# 2. constant forecast
def J(t):
    return 1/3 if t == 0 else (1/math.tanh(t))**2*(1-(t/math.sinh(t))**2)
def J_quad(t, n=200001):
    x = np.linspace(0, 1, n); w = np.exp(2*t*(x-1)); h = x[1]-x[0]
    I = lambda f: h*(f.sum()-0.5*(f[0]+f[-1]))
    r = w/I(w); m = I(r*x); v = I(r*(x-m)**2)
    return v*(r[0]+r[-1])**2
print("t, V X^2/(4 c0^2):", [(t, round(J(t)/4, 6)) for t in (0, .25, .5, 1, 2, 4, 8)])
check("closed form against quadrature", max(abs(J(t)-J_quad(t)) for t in (.25,.5,1,2,4)) < 1e-6)
g = np.linspace(0.01, 30, 30000)
check("V X^2/c0^2 >= 1/3 on a grid", min(J(t) for t in g) >= 1/3-1e-12)
c = [1.0]
for n in range(1, 40): c.append(c[-1]*4/((2*n+1)*(2*n+2)))
check("series of sinh^2", abs(sum(cn*1.3**(2*n) for n, cn in enumerate(c))*1.3**2-math.sinh(1.3)**2) < 1e-12
      and all(c[n]-2/3*c[n-1] < 0 for n in range(1, 40)))

# 3. linear Gaussian profiles x = b(t) e: e and r are independent centred Gaussians.
#    v' = Sigma - 2 a v - k v^2, k = (b/sz)^2, solved exactly for constant b; lam = b v/sz^2.
#    Segments: a resolved start, then a periodic pattern (b0 outside, L*b0 on a fraction q).
def ric(v0, k, a, Si, t):
    d = math.sqrt(a*a+k*Si); vp = Si/(a+d); vm = -(a+d)/k     # roots
    w = (v0-vp)/(v0-vm)*np.exp(-2*d*t)
    return (vp-vm*w)/(1-w)
def seg(v0, b, a, Si, sz, tt):                                  # values at tt and trapezoid weights
    v = ric(v0, (b/sz)**2, a, Si, tt); w = np.zeros_like(tt); d = np.diff(tt)
    w[:-1] += d/2; w[1:] += d/2
    return v, w
worst_acc = 0; worst_beta = 1e9; worst_ratio = 1e9; worst_Y = -1; ncase = nA = nAb = 0; gauss = []; maxL = 0; nY = 0
for a, Si, sz in ((.25, 1., 1.), (1e-3, 2., .5)):
    V0 = Si/(2*a); lam0 = math.sqrt(Si)/sz; c0 = sz*math.sqrt(Si)
    for zt in (1e-4, 1e-3, 1e-2):                               # error over V0
        b0 = c0/(zt*V0); rel = 1/(lam0*b0)                      # relaxation time of the error
        for q, L in ((0, 1), (.5, 1.2), (.1, 1.5), (1e-2, 3), (1e-3, 5), (1e-4, 20), (1e-5, 60)):
            for P in ((3.,) if q == 0 else (.3, 3., 30.)):
                per = P*rel; H = 2000/a if zt < 1e-3 else 400/a
                parts = []; v = V0; tstart = 40*rel
                tt = np.concatenate([[0], np.geomspace(1e-9*rel, tstart, 40000)])
                x, w = seg(v, b0, a, Si, sz, tt); parts.append((x, w, b0)); v = x[-1]
                nset = 60 if P < 1 else 12                          # settle to the periodic state, counted in the averages
                for _ in range(nset):
                    for bb, dur in ((b0, (1-q)*per), (L*b0, q*per)):
                        if dur > 0:
                            x, w = seg(v, bb, a, Si, sz, np.linspace(0, 1, 1501)**2*dur); parts.append((x, w, bb)); v = x[-1]
                nper = (H-tstart)/per-nset
                tt = np.linspace(0, 1, 12001)**2*(1-q)*per
                x, w = seg(v, b0, a, Si, sz, tt); parts.append((x, w*nper, b0)); v = x[-1]
                perlam = [(b0*x/sz**2, w)]
                if q:
                    tt = np.linspace(0, 1, 12001)**2*q*per
                    x, w = seg(v, L*b0, a, Si, sz, tt); parts.append((x, w*nper, L*b0)); v = x[-1]
                    perlam.append((L*b0*x/sz**2, w))
                av = lambda f: sum((f(x, b)*w).sum() for x, w, b in parts)/H
                VH = av(lambda x, b: x); rev = av(lambda x, b: b*x)
                S = av(lambda x, b: b*np.sqrt(x))*math.sqrt(2/math.pi)
                eps = av(lambda x, b: (b*x/sz**2/lam0-1)**2); rho = (V0-v)/(2*H*Si)
                worst_acc = max(worst_acc, abs(1-rev/c0-(VH/(2*V0)+eps/2-rho))); ncase += 1
                A = 1-VH/(2*V0)-1/(4*a*H)-19/6*eps**(2/3)
                for be in np.sqrt(2*V0)*np.geomspace(1e-3, 1, 200):
                    worst_beta = min(worst_beta, (VH-(A*be**2-2*lam0*S*be**3/(3*Si)))/VH)
                # E r^2 with restarts at multiples of T, computed over 60 blocks in the periodic state
                be = c0*A/S if A > 0 else 0
                if q and P == 3. and 0 < be**2 <= 2*V0 and eps > 1e-6:
                    T = eps**(-1/3)*be**2/Si; m = int(math.ceil(60*T/per))
                    if m <= 3000:
                        pat = np.concatenate([np.linspace(0, 1, 201)[:-1]**2*(1-q)*per, (1-q)*per+np.linspace(0, 1, 201)[:-1]**2*q*per])
                        t = (np.arange(m)[:, None]*per+pat[None, :]).ravel()
                        v1 = float(ric(v, (b0/sz)**2, a, Si, np.array([(1-q)*per]))[0])
                        l1 = b0*ric(v, (b0/sz)**2, a, Si, pat[:200])/sz**2
                        l2 = L*b0*ric(v1, (L*b0/sz)**2, a, Si, pat[200:]-(1-q)*per)/sz**2
                        gg = sz**2*(np.concatenate([l1, l2])-lam0)**2
                        gg = np.tile(gg, m); dd = np.diff(np.append(t, m*per))
                        cum = np.concatenate([[0], np.cumsum(gg*dd)])[:-1]        # decay dropped: an upper value
                        blk = np.floor(t/T).astype(int); first = np.searchsorted(blk, blk, side="left")
                        r2 = cum-cum[first]
                        epsp = (gg*dd).sum()/(m*per*Si)                            # epsilon of this window
                        worst_Y = max(worst_Y, (r2*dd).sum()/(m*per)/(T*Si*epsp)); nY += 1
                if A > 0:
                    nA += 1; nAb += q > 0; maxL = max(maxL, L)
                    worst_ratio = min(worst_ratio, VH/min(A**3*c0**2/(3*S**2), 2/3*A*V0))
                if q == 0 and zt == 1e-4: gauss.append(VH*S**2*3/c0**2)
print("cases", ncase, " with A>0:", nA, " of these with bursts:", nAb, " largest burst factor with A>0:", maxL)
check("accounting identity", worst_acc < 1e-6, "largest error %.1e" % worst_acc)
check("inequality for each beta on the grid", worst_beta >= 0, "smallest slack/V %.4f" % worst_beta)
check("mean square of r within the bound", worst_Y <= 1, "largest ratio %.3f in %d cases" % (worst_Y, nY))
check("theorem", worst_ratio >= 1, "smallest V_H / bound %.3f" % worst_ratio)
print("V gamma^2/(2k/3), constant b:", [round(float(x), 4) for x in gauss], " 6/pi =", round(6/math.pi, 4))

# 4. minimisation and roots
z = np.geomspace(1e-3, 1e2, 2000001)
for th in (1., 2.):
    f = z/2+1/(th*np.sqrt(z)); i = f.argmin()
    check("minimum at theta=%g" % th, abs(f[i]-1.5*th**(-2/3)) < 1e-9, "value %.6f at z=%.4f" % (f[i], z[i]))
zm, zp = 4*math.cos(4*math.pi/9)**2, 4*math.cos(2*math.pi/9)**2
check("roots", all(abs(s**3-3*s+1) < 1e-12 for s in (math.sqrt(zm), math.sqrt(zp))), "z- = %.6f, z+ = %.6f" % (zm, zp))
print("1.5*4^(-1/3) =", 1.5*4**(-1/3))

# 5. what the theorem gives at a fixed rent, long horizon, equilibrium with exact best reply:
#    gamma + eps/2 + u z/2 <= D = 1.5u+1.1u^2, z >= min{A^3 u^2/(theta gamma)^2, 2A/(3u)}, A = 1-uz/2-(19/6)eps^(2/3)
def zmin(u, th):
    D = 1.5*u+1.1*u*u
    ep = np.linspace(0, 2*D, 20001)
    def feasible(z):
        A = 1-u*z/2-19/6*ep**(2/3)
        gam = np.where(A > 0, np.maximum(A, 0)**1.5*u/(th*math.sqrt(z)), 0)
        gam = np.where(z >= 2*np.maximum(A, 0)/(3*u), 0, gam)
        return np.any(gam+ep/2+u*z/2 <= D)
    zs = np.geomspace(1e-6, 1.2, 6000)
    for z in zs:
        if feasible(z): return z
    return float("nan")
f = lambda u: 19/6*(3*u+2.2*u*u)**(2/3)-1
lo, hi = 0.01, 0.1
for _ in range(60):
    m = (lo+hi)/2; lo, hi = (m, hi) if f(m) < 0 else (lo, m)
print("A > 0 guaranteed for u < %.5f, k/V0 = 1.5u^3 < %.3e" % (lo, 1.5*lo**3))
print("u, k/V0, least V/V_*: every equilibrium, centred")
for u in (5e-2, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
    print("  %.0e  %.1e  %.4f  %.4f" % (u, 1.5*u**3, zmin(u, 2), zmin(u, 1)))
print("failures:", fails)
raise SystemExit(0 if not fails else 1)
