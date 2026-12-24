"""60-digit resolution of the s* discrepancy at the benchmark (N=4)."""
from mpmath import mp, mpf, iv
if not __debug__:
    raise SystemExit("run without -O: some tests are assert statements")
mp.dps = 60
a, Sig, sig, D, nu, chi, k = [mpf(x) for x in ('0.25', '1', '1', '0.1', '0.5', '0.02', '0.1')]
N = 4
al2 = mp.exp(-2 * a * D); Q = Sig * (1 - al2) / (2 * a); S = sig ** 2 * D; c = mp.exp(-nu * D) * al2
s_text, s_audit = mpf('0.7531089059'), mpf('0.7531088904')

def iota(s): return Q - (1 - al2) * s
def rho(s): return iota(s) / (D * s * (al2 * s + Q))

def res(g, s):
    gam = al2 * g + iota(s); phi = g / gam; y = 1 - phi; v = mp.sqrt(k / (2 * gam))
    return phi - y / N - 2 * v - 2 * c * phi * y * (phi - v) / (N * (1 - c * phi ** 2))

def gsol(s):
    lo, hi = mpf('0.2'), 2 - s
    assert res(lo, s) < 0 < res(hi, s)
    return mp.findroot(lambda g: res(g, s), (lo, hi), solver='anderson', tol=mpf(10) ** -110, maxsteps=500)

def W(s):
    g = gsol(s); gam = al2 * g + iota(s)
    beta = mp.sqrt(S * (gam - g) / (gam * g))
    return beta * g / D * (1 - mp.sqrt(2 * k * gam) / g) - chi * rho(s)

def dW(s):
    with mp.workdps(130):
        h = mpf(10) ** -40
        return (W(s + h) - W(s - h)) / (2 * h)

def golden(lo, hi, tol):
    r = (mp.sqrt(5) - 1) / 2
    x1, x2 = hi - r * (hi - lo), lo + r * (hi - lo)
    f1, f2 = W(x1), W(x2)
    while hi - lo > tol:
        if f1 < f2:
            lo, x1, f1 = x1, x2, f2; x2 = lo + r * (hi - lo); f2 = W(x2)
        else:
            hi, x2, f2 = x2, x1, f1; x1 = hi - r * (hi - lo); f1 = W(x1)
    return (lo + hi) / 2

def run():
    out = {}
    with mp.workdps(130):
        s_root = mp.findroot(dW, (mpf('0.753'), mpf('0.7532')), solver='anderson', tol=mpf(10) ** -100, maxsteps=200)
        s_gold = golden(mpf('0.74'), mpf('0.77'), mpf(10) ** -35)   # derivative free
        h = mpf(10) ** -30
        d2 = (W(s_root + h) - 2 * W(s_root) + W(s_root - h)) / h ** 2
        g = gsol(s_root)
        out.update(s=s_root, s_golden=s_gold, g=g, V=s_root + g, W=W(s_root), W2=d2,
                   dW_text=dW(s_text), dW_audit=dW(s_audit),
                   gap_text=W(s_root) - W(s_text), gap_audit=W(s_root) - W(s_audit))
    return out

def interval_certificate(radius='1e-20'):
    """Interval bracket of a stationary point: g enclosed by the sign of the monotone residual,
    then the sign of the implicit derivative dW/ds at s*-r and s*+r."""
    s0 = mpf(run()['s'])
    iv.dps = 60
    r = mpf(radius)
    signs = []
    for s in (s0 - r, s0 + r):
        g0 = gsol(s); eps = mpf('1e-45')
        iv_ = lambda x: iv.mpf(x)
        ia, iS, isig, iD, inu, ichi, ik = [iv.mpf(x) for x in ('0.25', '1', '1', '0.1', '0.5', '0.02', '0.1')]
        al = iv.exp(-2 * ia * iD); q = iS * (1 - al) / (2 * ia); cc = iv.exp(-inu * iD) * al; SS = isig ** 2 * iD
        si = iv.mpf(s)
        def ires(gg):
            gam = al * gg + q - (1 - al) * si; phi = gg / gam; y = 1 - phi; v = iv.sqrt(ik / (2 * gam))
            return phi - y / N - 2 * v - 2 * cc * phi * y * (phi - v) / (N * (1 - cc * phi ** 2))
        assert ires(iv.mpf(g0 - eps)).b < 0 and ires(iv.mpf(g0 + eps)).a > 0
        g = iv.mpf([g0 - eps, g0 + eps])
        io = q - (1 - al) * si; gam = al * g + io; phi = g / gam; y = 1 - phi; v = iv.sqrt(ik / (2 * gam))
        # partials of the residual in (g, s): gamma_g = al, gamma_s = -(1-al)
        def dres(gam_x, g_x):
            phi_x = (g_x * gam - g * gam_x) / gam ** 2
            v_x = -v * gam_x / (2 * gam)
            h = phi * y / (1 - cc * phi ** 2)
            h_phi = (1 - 2 * phi + cc * phi ** 2) / (1 - cc * phi ** 2) ** 2
            return phi_x * (1 + iv.mpf(1) / N) - 2 * v_x - 2 * cc / N * (h_phi * phi_x * (phi - v) + h * (phi_x - v_x))
        Rg, Rs = dres(al, iv.mpf(1)), dres(-(1 - al), iv.mpf(0))
        assert Rg.a > 0
        dg = -Rs / Rg
        dgam = al * dg - (1 - al)
        beta = iv.sqrt(SS * (gam - g) / (gam * g))
        # beta^2 = S (1/g - 1/gam)
        dbeta = SS * (-dg / g ** 2 + dgam / gam ** 2) / (2 * beta)
        root = iv.sqrt(2 * ik * gam)
        droot = ik * dgam / root
        doper = (dbeta * (g - root) + beta * (dg - droot)) / iD
        P = al * si + q
        rho_i = io / (iD * si * P)
        drho = rho_i * (-(1 - al) / io - 1 / si - al / P)
        d = doper - ichi * drho
        signs.append((d.a, d.b))
    return signs

if __name__ == '__main__':
    o = run()
    for k_, v in o.items():
        print(k_, mp.nstr(v, 45))
    p, m = interval_certificate()
    print(p, m)
    ok = p[0] > 0 and m[1] < 0
    print('derivative positive at s*-1e-20 and negative at s*+1e-20:', ok)
    raise SystemExit(0 if ok else 1)
