#!/usr/bin/env python3
"""Independent check of certify_g1.py with a different interval library (mpmath.iv) and a
different formulation.  Nothing is imported from the certifier and none of its output is read.

Variables: (sigma, y) with sigma = 1/gamma and y the trade share; phi = 1 - y.  The transition
is taken from the first-order condition and the value formula A = phi (1 - r)/(2 lambda), not
from the ratio recursion: with lambda = sqrt(y phi gamma), b = sqrt(y/(gamma phi)),
r = 2 tau b / phi, psi = 1 - y/phi - r = 2 c1 lambda A', the next share y' is the root of

    H(y', sigma') = sqrt(phi'/y') - 2 tau sqrt(sigma')/phi'  =  V(y, sigma)
                  = psi sqrt(alpha^2 phi + sigma) / (c1 sqrt(y phi)),      c1 = q alpha^2,

with sigma' = sigma/(alpha^2 phi + sigma); H decreases strictly in y' on (0,1).  The variable
called sigma here (1/gamma, not the noise volatility, which is 1) is called xi in the text.
Every check goes through require(), which raises (also under python -O).
"""
import sys
import time
from mpmath import iv, mp

PREC = 360
iv.prec = PREC
mp.prec = PREC

ONE = iv.mpf(1)
AL2 = ONE / 2
Q = iv.mpf(999) / 1000
TAU = ONE / 20000
C1 = Q * AL2
FIFTH = ONE / 5
HALF = ONE / 2


class CheckFailed(Exception):
    pass


def require(cond, what):
    if cond is not True:
        raise CheckFailed(what)


def digits(x, text, scale=0):
    """The interval x lies in [d, d + one unit of the last digit), d = text * 10^scale."""
    frac = len(text.split('.')[1])
    n = int(text.replace('.', ''))
    den = iv.mpf(10) ** (frac - scale)
    require(lt(iv.mpf(n) / den, x) and lt(x, iv.mpf(n + 1) / den), ('digits', text))


def I(a, b=None):
    return iv.mpf([a, a if b is None else b])


def L(x):
    return mp.mpf(x.a)


def U(x):
    return mp.mpf(x.b)


def lt(a, b):
    """True only if every point of a is below every point of b."""
    return mp.mpf(iv.mpf(a).b) < mp.mpf(iv.mpf(b).a)


def psi_of(s, y):
    phi = 1 - y
    r = 2 * TAU * iv.sqrt(y * s / phi) / phi
    return 1 - y / phi - r, r


def H(y, s):
    phi = 1 - y
    return iv.sqrt(phi / y) - 2 * TAU * iv.sqrt(s) / phi


def V(s, y, psi):
    phi = 1 - y
    return psi * iv.sqrt(AL2 * phi + s) / (C1 * iv.sqrt(y * phi))


def next_sigma(slo, shi, ylo, yhi):
    """sigma/(alpha^2 (1-y) + sigma) increases in sigma and in y."""
    a = I(slo) / (AL2 * (1 - I(ylo)) + I(slo))
    b = I(shi) / (AL2 * (1 - I(yhi)) + I(shi))
    return L(a), U(b)


def root(v, sbox, upper):
    """A point c certified to lie below (upper=False) or above (upper=True) every root of
    H(., s) = v for s in sbox; v is a point."""
    s = (sbox.a + sbox.b) / 2
    s = mp.mpf(s.a)
    tau = mp.mpf(1) / 20000
    vv = mp.mpf(v)
    # float guess by Newton in z = sqrt(phi/y), y = 1/(1+z^2)
    if not vv > 0:
        return None
    z = max(vv, mp.cbrt(2 * tau * mp.sqrt(s)))
    for _ in range(200):
        g = z - 2 * tau * mp.sqrt(s) * (1 + 1 / z**2) - vv
        d = 1 + 4 * tau * mp.sqrt(s) / z**3
        nz = z - g / d
        if abs(nz - z) <= abs(nz) * mp.mpf(2) ** (-(mp.prec - 20)):
            z = nz
            break
        z = nz
    y = 1 / (1 + z * z)
    pad = mp.mpf(2) ** (-(mp.prec - 40))
    for _ in range(40):
        c = y * (1 + pad) if upper else y * (1 - pad)
        if not 0 < c < 1:
            return None
        h = H(I(c), sbox)
        if (lt(h, I(v)) if upper else lt(I(v), h)):
            return c
        pad *= 64
    return None


def step(box):
    slo, shi, ylo, yhi = box
    s = I(slo, shi)
    y = I(ylo, yhi)
    a, b = next_sigma(slo, shi, ylo, yhi)
    # V decreases in y: evaluate at the endpoints of y, over the whole sigma interval
    Vs = []
    for yy in (ylo, yhi):
        p, _ = psi_of(s, I(yy))
        Vs.append(V(s, I(yy), p))
    Vmax, Vmin = U(Vs[0]), L(Vs[1])
    if not Vmin > 0:
        return None
    # H decreases in sigma': the smallest root belongs to the largest sigma'
    lo_ = root(Vmax, I(b), upper=False)
    hi_ = root(Vmin, I(a), upper=True)
    if lo_ is None or hi_ is None:
        return None
    return (a, b, lo_, hi_)


def next_share_above_half(box):
    """True if H(1/2, sigma') > V for every state of the box with psi > 0 (then y' > 1/2)."""
    slo, shi, ylo, yhi = box
    a, b = next_sigma(slo, shi, ylo, yhi)
    pmax = U(psi_of(I(slo), I(ylo))[0])          # psi decreases in sigma and in y
    if not pmax > 0:
        return True
    y = I(ylo, yhi)
    Vmax = I(pmax) * iv.sqrt(AL2 * (1 - I(ylo)) + I(shi)) / (C1 * iv.sqrt(y * (1 - y)))
    return lt(Vmax, H(HALF, I(a, b)))


def classify(box, nmax):
    fifth = L(FIFTH)
    for _ in range(nmax):
        slo, shi, ylo, yhi = box
        if yhi <= fifth:
            return True
        if not ylo > 0:
            return False
        if lt(psi_of(I(slo), I(ylo))[0], 0):
            return True
        if not lt(0, psi_of(I(shi), I(yhi))[0]):
            return next_share_above_half(box)
        box = step(box)
        if box is None:
            return False
    return False


def enclose(slo, shi, minw, nmax):
    """Hull of the shares in [1/5, 1/2] not excluded for sigma in [slo, shi].  A share <= 1/5
    belongs to no solution (lemma); a share >= 1/2 gives psi <= 0."""
    stack = [(L(FIFTH), mp.mpf(1) / 2)]
    Lm, Um, n = None, None, 0
    while stack:
        a, b = stack.pop()
        n += 1
        require(n < 200000, 'exclusion does not close')
        if classify((slo, shi, a, b), nmax):
            continue
        if b - a < minw:
            Lm = a if Lm is None else min(a, Lm)
            Um = b if Um is None else max(b, Um)
            continue
        m = (a + b) / 2
        stack.append((m, b))
        stack.append((a, m))
    require(Lm is not None, 'no survivor')
    return Lm, Um, n


def objects(box, nxt):
    """rho and 4 kappa from their definitions with lambda = sqrt(y phi gamma)."""
    slo, shi, ylo, yhi = box
    s, y = I(slo, shi), I(ylo, yhi)
    s1, y1 = I(nxt[0], nxt[1]), I(nxt[2], nxt[3])
    phi, phi1 = 1 - y, 1 - y1
    ratio_g = AL2 * phi + s                      # gamma'/gamma
    vth = AL2 * phi / ratio_g                    # alpha^2 g / gamma'
    rho = Q * vth * phi / phi1
    lam_ratio = iv.sqrt(y * phi / (y1 * phi1 * ratio_g))     # lambda/lambda'
    K = C1 * lam_ratio
    return rho, K


def show(x, n=10):
    return '[%s, %s]' % (mp.nstr(L(x), n), mp.nstr(U(x), n))


def check_A():
    print('== A. g_0 = 10^5 ==')
    s1 = I(1) / 50001
    Lm, Um, n = enclose(L(s1), U(s1), mp.mpf(2) ** (-240), 200)
    print('boxes', n, ' y_1 in [%s, %s]' % (mp.nstr(Lm, 40), mp.nstr(Um, 40)),
          'width %s' % mp.nstr(Um - Lm, 3))
    require(lt(I(Um) - I(Lm), iv.mpf(10) ** -68), 'width of y_1')
    digits(I(Lm, Um), '0.2879205254477835613059746890225212')
    T = 36
    boxes = [(L(s1), U(s1), Lm, Um)]
    for t in range(T + 1):
        boxes.append(step(boxes[-1]))
        require(boxes[-1] is not None, ('step', t))
    hpiv, piv = I(1), iv.mpf(705) / 1000
    hmin = None
    for t in range(1, T + 1):
        rho, K = objects(boxes[t - 1], boxes[t])
        sb = boxes[t - 1]
        if t <= 8:
            print('t=%d gamma=%s y=%s rho-1=%s' % (
                t, show(1 / I(sb[0], sb[1]), 14), show(I(sb[2], sb[3]), 14), show(rho - 1)))
        require(lt(1, rho) if t in (3, 4, 5, 6) else lt(rho, 1), ('rho', t))
        require(lt(K - 1, -iv.mpf(163) / 1000), ('4kappa', t))
        if t in (3, 4, 5, 6):
            digits(rho - 1, {3: '0.0001439647086', 4: '0.0008460377450',
                             5: '0.001387807417', 6: '0.000005305050472'}[t])
        if t == 5:
            digits(1 / I(sb[0], sb[1]), '801.476725674634')
            digits(I(sb[2], sb[3]), '0.2920998777485590')
        if t == 6:
            digits(I(sb[2], sb[3]), '0.2962685631605520')
        # pivots h_1 = 1, h_{t+1} = 1 - 4kappa_t/(4 h_t)
        hpiv = 1 - K / (4 * hpiv)
        require(lt(piv, hpiv), ('pivot', t + 1))
        hmin = L(hpiv) if hmin is None else min(hmin, L(hpiv))
    slo, shi = boxes[T][0], boxes[T][1]
    m = (slo + shi) / 2
    d = mp.mpf('1e-9')
    G = (m - d, m + d)
    require(G[0] < slo and shi < G[1], 'tail box contains the state')
    a, b, n = enclose(G[0], G[1], mp.mpf('1e-11'), 120)
    a2, b2 = next_sigma(G[0], G[1], a, b)
    print('tail box xi [%s, %s], y [%s, %s], image [%s, %s]' % tuple(
        mp.nstr(v, 14) for v in (G[0], G[1], a, b, a2, b2)))
    require(G[0] < a2 and b2 < G[1], 'tail box not invariant')
    rho, K = objects((G[0], G[1], a, b), (a2, b2, a, b))
    require(lt(rho, 1), 'tail rho')
    require(lt(K, iv.mpf(501) / 1000), 'tail 4kappa < 0.501')
    require(lt(K - 1, -iv.mpf(163) / 1000), 'tail 4kappa - 1 < -0.163')
    # tail pivots: h >= 7/10 at the last date, and h >= 7/10 gives h' > 0.705
    low = iv.mpf(7) / 10
    require(lt(low, hpiv), 'last pivot >= 7/10')
    require(lt(piv, 1 - I(U(K)) / (4 * low)), 'tail pivots')
    print('smallest pivot over t <= %d >= %s; all pivots > 0.705' % (T + 1, mp.nstr(hmin, 8)))
    print('tail rho', show(rho), ' 4kappa', show(K))
    # capacity rent k = 2 tau^2 <y/phi>
    acc = I(0)
    for t in range(1, T + 1):
        y = I(boxes[t - 1][2], boxes[t - 1][3])
        acc += (1 - Q) * Q ** (t - 1) * y / (1 - y)
    yt = I(a, b)
    acc += Q ** T * yt / (1 - yt)
    k = 2 * TAU ** 2 * acc
    print('k in', show(k))
    digits(k, '3.52316142', -9)


def check_B():
    print('== B. window gamma in [400, 1600] ==')
    stack = [(mp.mpf(1) / 1600 * (1 - mp.mpf(2) ** -100), mp.mpf(1) / 400 * (1 + mp.mpf(2) ** -100))]
    done, worst = 0, None
    while stack:
        a, b = stack.pop()
        if b - a <= (a + b) / 40:
            ylo, yhi, _ = enclose(a, b, mp.mpf('1e-6'), 50)
            box = (a, b, ylo, yhi)
            nx = step(box)
            if nx is not None:
                rho, _ = objects(box, nx)
                if lt(iv.mpf(10003) / 10000, rho):
                    done += 1
                    worst = L(rho - 1) if worst is None else min(worst, L(rho - 1))
                    continue
        require(b - a > mp.mpf('1e-9'), 'window does not close')
        m = (a + b) / 2
        stack += [(m, b), (a, m)]
    print('boxes', done, ' smallest rho-1 >=', mp.nstr(worst, 6))


def y_of_w(w):
    return w * w / (1 + w * w)


def check_C():
    print('== C. strip ==')
    n = 64
    lows, ups = [], []
    for i in range(n):
        a, b = mp.mpf(i) / n, mp.mpf(i + 1) / n
        ylo, yhi, _ = enclose(a, b, mp.mpf(1) / 512, 50)
        wlo = iv.sqrt(I(ylo) / (1 - I(ylo)))
        whi = iv.sqrt(I(yhi) / (1 - I(yhi)))
        require(lt(I(5) / 8 + I(b) / 5, wlo), ('strip low', i))
        require(lt(whi, I(7) / 8), ('strip high', i))
        lows.append(L(wlo))
        ups.append(U(whi))
    print('w in [%s, %s] on the strip' % (mp.nstr(min(lows), 6), mp.nstr(max(ups), 6)))
    print('== D. cone ==')
    stack = [(mp.mpf(0), mp.mpf(1), mp.mpf(5) / 8, mp.mpf(7) / 8)]
    done, mu_min = 0, None
    while stack:
        sa, sb, wa, wb = stack.pop()
        if wb <= mp.mpf(5) / 8 + sa / 5:
            continue
        mu, gr = cone(sa, sb, wa, wb)
        if mu is not None and lt(iv.mpf(1002) / 1000, mu) and lt(gr, mu):
            done += 1
            mu_min = L(mu) if mu_min is None else min(mu_min, L(mu))
            continue
        require(sb - sa > mp.mpf(2) ** -12, 'cone condition fails')
        if sb - sa >= (wb - wa) * 4:
            m = (sa + sb) / 2
            stack += [(sa, m, wa, wb), (m, sb, wa, wb)]
        else:
            m = (wa + wb) / 2
            stack += [(sa, sb, wa, m), (sa, sb, m, wb)]
    print('boxes', done, ' inf mu >=', mp.nstr(mu_min, 6))


def cone(sa, sb, wa, wb):
    """Implicit differentiation of H(y', sigma') = V(y, sigma), converted to (ln sigma, w)."""
    s, w = I(sa, sb), I(wa, wb)
    ylo, yhi = L(y_of_w(I(wa))), U(y_of_w(I(wb)))
    y = I(ylo, yhi)
    phi = 1 - y
    psi, r = psi_of(s, y)
    if not lt(0, psi):
        return None, None
    nx = step((sa, sb, ylo, yhi))
    if nx is None:
        return None, None
    s1, y1 = I(nx[0], nx[1]), I(nx[2], nx[3])
    phi1 = 1 - y1
    D = AL2 * phi + s
    vth = AL2 * phi / D
    v = V(s, y, psi)
    dpsi_dy = -1 / phi**2 - 2 * TAU * iv.sqrt(s) * (iv.sqrt(1 / (y * phi**3)) / 2
                                                    + 3 * iv.sqrt(y / phi**5) / 2)
    Vy = dpsi_dy / psi - (AL2 / 2) / D - (1 - 2 * y) / (2 * y * phi)
    Vl = -r / (2 * psi) + s / (2 * D)
    Hy = -1 / (2 * iv.sqrt(y1**3 * phi1)) - 2 * TAU * iv.sqrt(s1) / phi1**2
    Hl = -TAU * iv.sqrt(s1) / phi1
    dy_dy = (v * Vy - Hl * AL2 / D) / Hy
    dy_dl = (v * Vl - Hl * vth) / Hy
    w1 = iv.sqrt(y1 / phi1)
    dw_dw = dy_dy * (w * phi**2) / (w1 * phi1**2)
    dw_dl = dy_dl / (2 * w1 * phi1**2)
    mu = dw_dw - abs(dw_dl)
    growth = vth + (AL2 / D) * 2 * w * phi**2          # c = 1
    return mu, growth


if __name__ == '__main__':
    t0 = time.time()
    print('mpmath.iv, precision', PREC, 'bits')
    parts = sys.argv[1:] or ['A', 'B', 'C']
    if 'A' in parts:
        check_A()
        sys.stdout.flush()
    if 'B' in parts or 'C' in parts:
        iv.prec = mp.prec = 120
        AL2 = iv.mpf(1) / 2
        Q = iv.mpf(999) / 1000
        TAU = iv.mpf(1) / 20000
        C1 = Q * AL2
        FIFTH = iv.mpf(1) / 5
        HALF = iv.mpf(1) / 2
    if 'B' in parts:
        check_B()
        sys.stdout.flush()
    if 'C' in parts:
        check_C()
    print('ALL CHECKS PASSED')
    print('seconds: %.1f' % (time.time() - t0), file=sys.stderr)
