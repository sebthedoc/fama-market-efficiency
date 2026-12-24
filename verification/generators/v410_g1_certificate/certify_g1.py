#!/usr/bin/env python3
"""Interval certificate (python-flint / Arb ball arithmetic) for a violation of (G1).

Economy: N = 1, Delta = 1, alpha^2 = 1/2, q = 999/1000, sigma = 1, iota = 1, tau = 1/20000,
so chi = 4 tau^2 S / N^2 = 10^-8 and c_1 = q alpha^2.  State (s, w) with s = 1/gamma and
w = sqrt(y/(1-y)), so that phi = 1/(1+w^2), eta = w^2, r = sqrt(chi s) w (1+w^2),
psi = 1 - w^2 - r, D = alpha^2 phi + s, theta_next := vartheta = alpha^2 phi / D, s' = s/D, and
w' is the unique positive root of w' = M (1 - sqrt(chi s') w' (1+w'^2)),
M = q vartheta sqrt(D) w / psi = q alpha^2 phi w / (sqrt(D) psi).
rho = q vartheta (1+w'^2)/(1+w^2),   4 kappa = (1+w'^2) psi / (1 - r').

Every solution has w_t in (1/2, 1) for all t (lemma in the .tex: a state with w <= 1/2 belongs to
no solution; w >= 1 gives psi <= 0).  Every bound below is a ball with exact rational inputs.
Every check goes through require(), which raises (also under python -O); the program ends with
'ALL CHECKS PASSED' only if all of them hold.  The variable written s here (1/gamma) is called
xi in the text of the theorem.
"""
import sys
import time
from flint import arb, fmpq, ctx

PREC = 700
ctx.prec = PREC

AL2 = fmpq(1, 2)
Q = fmpq(999, 1000)
CHI = fmpq(1, 10**8)
GAMMA1 = 50001                      # alpha^2 * 10^5 + 1
HALF = fmpq(1, 2)

al2, qq, chi = arb(AL2), arb(Q), arb(CHI)
PAD = arb(2) ** (-(PREC - 60))


class CheckFailed(Exception):
    pass


def require(cond, what):
    if cond is not True:
        raise CheckFailed(what)


def digits(x, text, scale=0):
    """The ball x lies in [d, d + one unit of the last digit of d), d = text * 10^scale."""
    frac = len(text.split('.')[1])
    n = int(text.replace('.', ''))
    a = fmpq(n, 10**frac) / 10**(-scale)
    b = fmpq(n + 1, 10**frac) / 10**(-scale)
    require(bool(x >= arb(a)) and bool(x < arb(b)), ('digits', text, x.str(40)))


def pt(x):
    """Exact-rational or point ball."""
    return x if isinstance(x, arb) else arb(x)


def lo(x):
    return x.lower()


def hi(x):
    return x.upper()


def hull(a, b):
    return a.union(b)


def sq_mono(a, b):
    """sqrt on [a,b], a >= 0 point balls."""
    a = a if a > 0 else arb(0)
    return hull(a.sqrt(), b.sqrt())


# ---------------------------------------------------------------- one step
class Undecided(Exception):
    pass


def psi_at(s, w):
    return 1 - w * w - (chi * s).sqrt() * w * (1 + w * w)


def M_at(slo, shi, w):
    """M on s in [slo, shi] at a point w (psi > 0 is required)."""
    S = hull(slo, shi)
    ss = sq_mono(chi * slo, chi * shi)
    phi = 1 / (1 + w * w)
    D = al2 * phi + S
    psi = 1 - w * w - ss * w * (1 + w * w)
    if not psi > 0:
        raise Undecided
    return qq * al2 * phi * w / (D.sqrt() * psi)


def root_bound(M, E, upper):
    """A certified bound for the unique positive root of h(w) = w + M (E w (1+w^2) - 1).
    M, E >= 0 are point balls (M the lower/upper bound of M, E the upper/lower bound of E)."""
    m, e = M.mid(), E.mid()
    w = m
    for _ in range(200):
        h = w + m * (e * w * (1 + w * w) - 1)
        d = 1 + m * e * (1 + 3 * w * w)
        nw = (w - h / d).mid()
        if abs(nw - w) <= PAD * (1 + abs(nw)):
            w = nw
            break
        w = nw
    pad = PAD * (1 + abs(w))
    for _ in range(40):
        c = (w + pad).mid() if upper else (w - pad).mid()
        h = c + M * (E * c * (1 + c * c) - 1)
        if (h > 0) if upper else (h < 0):
            return c
        pad *= 16
    raise Undecided


def step(box):
    """box = (slo, shi, wlo, whi), psi > 0 certified on it.  Returns the image box."""
    slo, shi, wlo, whi = box
    # s' = s/(alpha^2/(1+w^2) + s) increases in s and in w
    s_lo = lo(slo / (al2 / (1 + wlo * wlo) + slo))
    s_hi = hi(shi / (al2 / (1 + whi * whi) + shi))
    # M increases in w
    Mlo = lo(M_at(slo, shi, wlo))
    Mhi = hi(M_at(slo, shi, whi))
    E_lo = lo((chi * s_lo).sqrt()) if s_lo > 0 else arb(0)
    E_hi = hi((chi * s_hi).sqrt())
    wl = root_bound(Mlo, E_hi, upper=False)
    wh = root_bound(Mhi, E_lo, upper=True)
    if not s_lo > 0:
        s_lo = arb(0)
    return (s_lo, s_hi, wl, wh)


def next_w_at_least_one(box):
    """True if every state of the box with psi > 0 has w' >= 1, hence psi' <= 0.
    psi <= psi(slo, wlo) on the box, so M >= q alpha^2 phi(whi) wlo / (sqrt(D_max) psi(slo,wlo)),
    s' <= shi/(alpha^2 phi(whi) + shi), and the root w' increases in M and decreases in s'."""
    slo, shi, wlo, whi = box
    pmax = hi(psi_at(slo, wlo))
    if not pmax > 0:
        return True
    Mmin = lo(qq * al2 * (1 / (1 + whi * whi)) * wlo / ((al2 / (1 + wlo * wlo) + shi).sqrt() * pmax))
    E_hi = hi((chi * hi(shi / (al2 / (1 + whi * whi) + shi))).sqrt())
    try:
        return root_bound(Mmin, E_hi, upper=False) >= 1
    except Undecided:
        return False


def classify(slo, shi, wlo, whi, nmax):
    """True if no solution starts in the box."""
    box = (slo, shi, wlo, whi)
    for _ in range(nmax):
        slo, shi, wlo, whi = box
        if not whi > HALF:
            if whi <= arb(HALF):
                return True                 # w <= 1/2: trapped
            return False
        if psi_at(slo, wlo) < 0:
            return True                     # psi <= 0 on the whole box
        if not (psi_at(shi, whi) > 0):
            return next_w_at_least_one(box)
        try:
            box = step(box)
        except Undecided:
            return False
    return False


def enclose(slo, shi, minw, nmax=200):
    """Hull of the w in [1/2, 1] that are not excluded, for s in [slo, shi].
    Every w outside the returned interval is excluded (w<=1/2, w>=1 by the two lemmas)."""
    a, b = arb(fmpq(1, 2)), arb(1)
    stack = [(a, b)]
    surv = []
    count = 0
    while stack:
        a, b = stack.pop()
        count += 1
        require(count < 400000, 'exclusion does not close')
        if classify(slo, shi, a, b, nmax):
            continue
        if hi(b - a) < minw:
            surv.append((a, b))
            continue
        m = ((a + b) / 2).mid()
        stack.append((m, b))
        stack.append((a, m))
    require(len(surv) > 0, 'no survivor (would contradict existence)')
    L = surv[0][0]
    U = surv[0][1]
    for a, b in surv[1:]:
        if a < L:
            L = a
        if b > U:
            U = b
    return L, U, count


def f(x, n=12):
    return x.str(n, radius=True)


def rat(p, q_=1):
    return arb(fmpq(p, q_))


def box_objects(box, nxt):
    """rho_t, 4kappa_t on consecutive state boxes (nxt = step(box))."""
    slo, shi, wlo, whi = box
    s = hull(slo, shi)
    w = hull(wlo, whi)
    w1 = hull(nxt[2], nxt[3])
    s1 = hull(nxt[0], nxt[1])
    phi = 1 / (1 + w * w)
    vth = al2 * phi / (al2 * phi + s)
    rho = qq * vth * (1 + w1 * w1) * phi
    psi = 1 - w * w - sq_mono(chi * slo, chi * shi) * w * (1 + w * w)
    r1 = sq_mono(chi * nxt[0], chi * nxt[1]) * w1 * (1 + w1 * w1)
    K = (1 + w1 * w1) * psi / (1 - r1)
    return rho, K


# ================================================================ Part A: g_0 = 10^5
def part_A():
    print('== A. the economy of the statement, g_0 = 10^5 (gamma_1 = 50001) ==')
    s1 = arb(fmpq(1, GAMMA1))
    L, U, n = enclose(lo(s1), hi(s1), arb(2) ** (-230), nmax=200)
    print('boxes examined:', n)
    y1 = lambda w: w * w / (1 + w * w)
    print('every solution has y_1 in', f(hull(y1(L), y1(U)), 45), ' width <', f(hi(y1(U) - y1(L)), 3))
    T = 45
    boxes = [(lo(s1), hi(s1), L, U)]
    for t in range(T + 1):
        boxes.append(step(boxes[-1]))
    res = {}
    K_max = None
    for t in range(1, T + 1):
        b, nb = boxes[t - 1], boxes[t]
        rho, K = box_objects(b, nb)
        s = hull(b[0], b[1])
        w = hull(b[2], b[3])
        res[t] = (1 / s, w * w / (1 + w * w), rho - 1, K - 1)
        if t <= 12 or t % 10 == 0 or t == T:
            print('t=%2d gamma=%s y=%s rho-1=%s 4kappa-1=%s' % (
                t, f(1 / s), f(w * w / (1 + w * w)), f(rho - 1, 8), f(K - 1, 8)))
    for t in range(1, T + 1):
        r = res[t][2]
        if t in (3, 4, 5, 6):
            require(r > 0, ('rho>1', t))
        else:
            require(r < 0, ('rho<1', t))
        require(res[t][3] < arb(fmpq(-163, 1000)), ('4kappa', t))
    # the digits printed in the theorem
    require(hi(y1(U) - y1(L)) < arb(fmpq(1, 10**68)), 'width of y_1')
    digits(hull(y1(L), y1(U)), '0.2879205254477835613059746890225212')
    digits(res[3][2], '0.0001439647086')
    digits(res[4][2], '0.0008460377450')
    digits(res[5][2], '0.001387807417')
    digits(res[6][2], '0.000005305050472')
    digits(res[5][0], '801.476725674634')
    digits(res[5][1], '0.2920998777485590')
    digits(res[6][1], '0.2962685631605520')
    print('rho_t>1 exactly at t = 3,4,5,6 among t <= %d; 4kappa_t-1 < -0.163 for t <= %d' % (T, T))
    print('rho_3-1, rho_4-1, rho_5-1, rho_6-1 =', ', '.join(f(res[t][2], 10) for t in (3, 4, 5, 6)))
    print('gamma_5 =', f(res[5][0], 16), ' y_5 =', f(res[5][1], 16), ' y_6 =', f(res[6][1], 16))

    # tail: an invariant box
    slo, shi, wlo, whi = boxes[T]          # state T+1
    sm = ((slo + shi) / 2).mid()
    d = arb(fmpq(1, 10**9))
    Glo, Ghi = lo(sm - d), hi(sm + d)
    require(Glo < slo and shi < Ghi, 'tail box contains s_46')
    Jlo, Jhi, n = enclose(Glo, Ghi, arb(fmpq(1, 10**11)), nmax=120)
    img = step((Glo, Ghi, Jlo, Jhi))
    print('tail box: xi in [%s, %s], w in [%s, %s] (%d boxes)' % (
        f(Glo, 14), f(Ghi, 14), f(Jlo, 14), f(Jhi, 14), n))
    print('image of xi: [%s, %s]' % (f(img[0], 14), f(img[1], 14)))
    require(Glo < img[0] and img[1] < Ghi, 'tail box not invariant')
    nxt = (img[0], img[1], Jlo, Jhi)       # next state: s' in G and w' in J(G)
    rho, K = box_objects((Glo, Ghi, Jlo, Jhi), nxt)
    require(rho < 1, 'tail rho')
    require(K < arb(fmpq(501, 1000)), 'tail 4kappa < 0.501')
    require(K - 1 < arb(fmpq(-163, 1000)), 'tail 4kappa - 1 < -0.163')
    print('tail t >= %d: rho-1 in %s, 4kappa-1 in %s' % (T + 1, f(rho - 1, 6), f(K - 1, 6)))
    print('rho_t < 1 for every t >= 7; 4kappa_t < 1 for every t >= 1')

    # pivots of the tridiagonal test: h_1 = 1, h_{t+1} = 1 - 4kappa_t/(4 h_t)
    h = arb(1)
    hmin = arb(1)
    for t in range(1, T + 1):
        h = 1 - (res[t][3] + 1) / (4 * h)
        hmin = h if lo(h) < lo(hmin) else hmin
    Khi = hi(K)
    low = arb(fmpq(7, 10))
    require(h > low, 'h_46 >= 7/10')
    piv = arb(fmpq(705, 1000))
    require(1 - Khi / (4 * low) > piv and piv > low, 'tail pivots: h >= 7/10 gives h\' > 0.705')
    require(hmin > piv, 'pivots exceed 0.705')
    print('smallest pivot over t <= %d: %s; h_t > 0.705 for all t' % (T + 1, f(hmin, 8)))

    # capacity rent k = 2 tau^2 S <eta>, <f> = (1-q) sum q^(t-1) f_t, eta = w^2
    acc = arb(0)
    for t in range(1, T + 1):
        w = hull(boxes[t - 1][2], boxes[t - 1][3])
        acc += (1 - qq) * qq ** (t - 1) * w * w
    wt = hull(Jlo, Jhi)
    acc += qq ** T * wt * wt
    k = 2 * arb(fmpq(1, 20000)) ** 2 * acc
    print('capacity rent k =', f(k, 12))
    digits(k, '3.52316142', -9)


# ================================================================ Part B: window in gamma
def part_B():
    print('== B. every state of a solution with gamma in [400, 1600] has rho > 1 ==')
    stack = [(fmpq(1, 1600), fmpq(1, 400))]
    done = 0
    worst = None
    while stack:
        a, b = stack.pop()
        A, B = arb(a), arb(b)
        ok = False
        if b - a <= (a + b) / 2 / 20:
            L, U, _ = enclose(lo(A), hi(B), arb(fmpq(1, 10**6)), nmax=60)
            box = (lo(A), hi(B), L, U)
            nx = step(box)
            rho, _ = box_objects(box, nx)
            if rho > arb(fmpq(10003, 10**4)):
                ok = True
                m = lo(rho - 1)
                if worst is None or m < worst:
                    worst = m
        if ok:
            done += 1
            continue
        require(b - a > fmpq(1, 10**9), 'window does not close')
        m = (a + b) / 2
        stack.append((m, b))
        stack.append((a, m))
    print('xi-boxes: %d; smallest certified rho-1 = %s' % (done, f(worst, 6)))


# ================================================================ Part C: all g_0
WLO, WHI = fmpq(5, 8), fmpq(7, 8)
SLOPE = fmpq(1, 5)
CONE_C = fmpq(1)


def part_C():
    print('== C. strip: every solution state has 5/8 + xi/5 <= w <= 7/8, all gamma >= 1 ==')
    n = 64
    Lmin, Umax = arb(1), arb(0)
    worst_gap = None
    for i in range(n):
        a, b = arb(fmpq(i, n)), arb(fmpq(i + 1, n))
        L, U, _ = enclose(lo(a) if i else arb(0), hi(b), arb(fmpq(1, 128)), nmax=60)
        if L < Lmin:
            Lmin = L
        if U > Umax:
            Umax = U
        require(L > arb(WLO + fmpq(i + 1, n) * SLOPE), ('strip', i))
        g = lo(L - arb(WLO + fmpq(i + 1, n) * SLOPE))
        if worst_gap is None or g < worst_gap:
            worst_gap = g
    print('w >= 5/8 + xi/5 holds on every xi-box; smallest margin', f(worst_gap, 4))
    print('w hull over xi in [0,1]:', f(Lmin, 8), f(Umax, 8))
    require(Lmin > arb(WLO) and Umax < arb(WHI), 'strip hull')

    print('== D. cone condition on xi in [0,1], 5/8 + xi/5 <= w <= 7/8 ==')
    c = arb(CONE_C)
    stack = [(fmpq(0), fmpq(1), WLO, WHI)]
    done, mu_min, slack_min = 0, None, None
    while stack:
        sa, sb, wa, wb = stack.pop()
        if wb <= WLO + sa * SLOPE:      # box lies outside the region w >= 5/8 + s/5
            continue
        good = False
        try:
            mu, growth = cone_box(sa, sb, wa, wb)
            if mu > arb(fmpq(1002, 1000)) and growth <= c * mu:
                good = True
        except Undecided:
            pass
        if good:
            done += 1
            v = lo(mu)
            if mu_min is None or v < mu_min:
                mu_min = v
            sl = lo(c * mu - growth)
            if slack_min is None or sl < slack_min:
                slack_min = sl
            continue
        require(sb - sa > fmpq(1, 2**14), 'cone condition fails')
        if (sb - sa) / 1 >= (wb - wa) * 4:
            m = (sa + sb) / 2
            stack += [(sa, m, wa, wb), (m, sb, wa, wb)]
        else:
            m = (wa + wb) / 2
            stack += [(sa, sb, wa, m), (sa, sb, m, wb)]
    print('boxes: %d; inf mu >= %s; smallest slack c*mu - growth >= %s' % (done, f(mu_min, 6), f(slack_min, 6)))


def cone_box(sa, sb, wa, wb):
    """mu <= |d w'|/|d w| and growth >= |d ln s'|/|d w| on the cone |d ln s| <= c |d w|."""
    slo, shi = arb(sa), arb(sb)
    slo = lo(slo) if sa else arb(0)
    shi = hi(shi)
    wlo, whi = lo(arb(wa)), hi(arb(wb))
    s = hull(slo, shi)
    w = hull(wlo, whi)
    ss = sq_mono(chi * slo, chi * shi)
    phi = 1 / (1 + w * w)
    D = al2 * phi + s
    vth = al2 * phi / D
    r = ss * w * (1 + w * w)
    psi = 1 - w * w - r
    if not psi > 0:
        raise Undecided
    M = qq * al2 * phi * w / (D.sqrt() * psi)
    nx = step((slo, shi, wlo, whi))
    w1 = hull(nx[2], nx[3])
    E1 = sq_mono(chi * nx[0], chi * nx[1])
    r1 = E1 * w1 * (1 + w1 * w1)
    den = 1 + M * E1 * (1 + 3 * w1 * w1)
    dw_lnM = -2 * w * phi + 1 / w + w * phi * vth + (2 * w + ss * (1 + 3 * w * w)) / psi
    dl_lnM = -(1 - vth) / 2 + r / (2 * psi)
    dw_w1 = M * ((1 - r1) * dw_lnM - r1 * w * phi * vth) / den
    dl_w1 = M * ((1 - r1) * dl_lnM - r1 * vth / 2) / den
    c = arb(CONE_C)
    mu = dw_w1 - c * abs(dl_w1)
    growth = vth * (c + 2 * w * phi)
    if not (mu.is_finite() and growth.is_finite()):
        raise Undecided
    return mu, growth


if __name__ == '__main__':
    t0 = time.time()
    print('python-flint ball arithmetic, precision', PREC, 'bits')
    parts = sys.argv[1:] or ['A', 'B', 'C']
    if 'A' in parts:
        part_A()
        sys.stdout.flush()
    if 'B' in parts:
        ctx.prec = 200
        globals()['PAD'] = arb(2) ** (-140)
        part_B()
        sys.stdout.flush()
    if 'C' in parts:
        ctx.prec = 200
        globals()['PAD'] = arb(2) ** (-140)
        part_C()
    print('ALL CHECKS PASSED')
    print('seconds: %.1f' % (time.time() - t0), file=sys.stderr)
