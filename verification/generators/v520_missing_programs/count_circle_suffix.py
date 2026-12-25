#!/usr/bin/env python3
"""Certificate "half-plane conditions on the unit circle" (label cb:cert:circle, Appendix 4E), by a program of its own.

Claim. For every N >= 2, every fixed point whose word of signs has no run of + longer than 25, every |mu| = 1 and n < N:
   Re H_n > 0 if s_n = s_(n+1) = + (n <= N-2),   Re(H_n conj(mu)) > 0 otherwise,   and tau_(n+1) is finite.

Method. A word is read from n = N-1 downwards as blocks (+^r, -), 0 <= r <= 25, and one incomplete block. The text attaches
a disc for tau to each cell of a uniform grid in u. This program has no grid: a state is what is known of the last
blocks. The states are
   - leaves: a suffix (r_1,...,r_k) of the block history, with the interval of u that follows from it and u in [-3,0] before it;
     a leaf is split by one more earlier block until the interval is short;
   - short histories: complete histories that are shorter than the leaves they end, with their own u.
Every finite history belongs to exactly one state. For an arc of mu, a disc for tau is attached to each state. The discs
are PROPOSED in floating point (numpy) and then PROVED in ball arithmetic (python-flint, 100 bits, outward rounding):
one pass checks every half-plane condition over the disc and the arc, and that every block maps the disc of a state into
the discs of the states that can follow. The image of a disc is bounded by the exact Moebius difference in tau and by
the mean value theorem in (mu, y). An arc without proof is tried with finer states and then bisected.
The lower half of the circle follows by conjugation.

Taken from the text and not proved here: equation cb:eq:root with the uniqueness of its root of each sign and its
monotonicity in u, and the recursion cb:eq:tau.

Exit code 0 only if every line is PASS.   Run: python3 -B count_circle_suffix.py
"""
import sys
from fractions import Fraction as Q
import numpy as np
from flint import arb, acb, ctx

ctx.prec = 100
R = 25
FAILED = []


def check(name, ok, info=''):
    ok = ok is True
    print('%s  %s%s' % ('PASS' if ok else 'FAIL', name, '  ' + info if info else ''), flush=True)
    if not ok:
        FAILED.append(name)


# ---------------------------------------------------------------- roots of 8(1-2u) t^2 (1-t) = 1-2t
EPS = 2.0**-46


def cubic(u, t):
    u, t = arb(u), arb(t)
    return 8 * (1 - 2 * u) * t * t * (1 - t) - (1 - 2 * t)


def approx(u, sign):
    d = 8 * (1 - 2 * u)
    lo, hi = (0.0, 0.5) if sign > 0 else (-6.0, 0.0)
    for _ in range(58):
        m = (lo + hi) / 2
        if (d * m * m * (1 - m) < 1 - 2 * m) == (sign > 0):
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


def step_u(iv, sign):
    """Floats [a,b] that hold the root of this sign for every u in iv; the signs of the cubic are decided in balls.
    The positive root increases with u, the negative one decreases."""
    ua, ub = iv
    if sign > 0:
        a, b = approx(ua, 1) - EPS, approx(ub, 1) + EPS
        ok = a > 0 and b < 0.5 and bool(cubic(ua, a) < 0) and bool(cubic(ub, b) > 0)
    else:
        a, b = approx(ub, -1) - EPS, approx(ua, -1) + EPS
        ok = b < 0 and bool(cubic(ub, a) > 0) and bool(cubic(ua, b) < 0)
    if not ok:
        raise ArithmeticError('root not enclosed')
    return a, b


def blocks(iv, word):
    for r in word:
        for _ in range(r):
            iv = step_u(iv, 1)
        iv = step_u(iv, -1)
    return iv


class Y:
    """y = (1-2u)/(2(1-u)) over an interval of u, and what the recursion needs of it."""
    def __init__(self, iv):
        y = lambda u: (1 - 2 * arb(u)) / (2 * (1 - arb(u)))   # decreasing in u
        self.ball = y(iv[1]).union(y(iv[0]))
        self.mid = self.ball.mid()
        self.rad = (self.ball - self.mid).abs_upper()
        b = self.ball
        self.c, self.cm = (1 - 2 * b) * (1 - b), (1 - 2 * self.mid) * (1 - self.mid)
        self.yc2, self.dc = 2 * b * self.c, 4 * b - 3
        self.dyc2 = 2 * (self.c + b * self.dc)
        self.size = self.yc2.abs_upper()
        self.f = (float(self.mid), float(self.rad))


class States:
    def __init__(self, width, runs=R):
        self.runs = runs
        leaves, stack = [], [(r,) for r in range(runs + 1)]
        while stack:
            w = stack.pop()
            iv = blocks((-3.0, 0.0), w)
            if iv[1] - iv[0] > width:
                stack += [(r,) + w for r in range(runs + 1)]
            else:
                leaves.append((w, iv))
        leaves.sort()
        words = {w for w, _ in leaves}
        short = sorted({w[i:] for w in words for i in range(1, len(w) + 1)}, key=lambda w: (len(w), w))   # () first
        self.words = short + [w for w, _ in leaves]
        self.short = len(short)
        self.u = [blocks((0.0, 0.0), w) for w in short] + [iv for _, iv in leaves]
        index = {w: i for i, w in enumerate(self.words)}
        if self.words[0] != () or words & set(short):
            raise ArithmeticError('states are not separated')
        self.next = []            # next[i][j]: the states that can follow state i after the block (+^j, -)
        for i, w in enumerate(self.words):
            row = []
            for j in range(runs + 1):
                h = w + (j,)
                if i < self.short:
                    k = [index[h[a:]] for a in range(len(h) + 1) if h[a:] in index and (a == 0 or index[h[a:]] >= self.short)][:1]
                else:             # an unknown earlier part: every leaf or short history that agrees with h
                    k = [m for m, t in enumerate(self.words) if
                         (m >= self.short and t == h[-len(t):]) or (len(t) >= len(h) and t[-len(h):] == h)]
                if not k:
                    raise ArithmeticError('a history without a state')
                row.append(k)
            self.next.append(row)
        self.plus, self.minus = [], []
        for iv in self.u:
            p, m = [], []
            for j in range(runs + 1):
                m.append(Y(step_u(iv, -1)))
                if j < runs:
                    iv = step_u(iv, 1)
                    p.append(Y(iv))
            self.plus.append(p)
            self.minus.append(m)
        # the same as float arrays, for the proposal
        arr = lambda t, j: (np.array([x[j].f[0] for x in t]), np.array([x[j].f[1] for x in t]))
        self.fp = [arr(self.plus, j) for j in range(runs)]
        self.fm = [arr(self.minus, j) for j in range(runs + 1)]
        self.edges = [tuple(np.array(z) for z in zip(*[(i, k) for i in range(len(self.u)) for k in self.next[i][j]])) for j in range(runs + 1)]


# ---------------------------------------------------------------- the proposal (floating point, proves nothing)
def f_step(m, rho, mu, dl, y, dy):
    c = (1 - 2 * y) * (1 - y)
    l = mu * y + 1 - 2 * y
    w, H = y + c * m, l - 2 * y * c * m
    ny = (mu - 2) * w + l * (1 + (4 * y - 3) * m)
    hy = (mu - 2) - 2 * (c + y * (4 * y - 3)) * m
    # room for what the balls add: they see mu in a square of half-side dl, and y in every place where it occurs
    dl_, dl_y = 1.4143 * y * dl + 4 * dy, 1.4143 * dl
    k, a = abs(2 * y * c) * rho, np.maximum(abs(H) - dl_ - 4 * dy, 1e-9)
    al = abs(l) + dl_
    r = np.where(a > k, al * (abs(c) + 2 * dy) * (abs(l + 2 * y * y) + dl_ + 5 * dy) * rho / (a * np.maximum(a - k, 1e-9)), 1e9)
    r = r + (abs(2 * y * c * m * w) * y + 8 * dy) / a**2 * dl
    r = r + (abs(ny * H - l * w * hy) + 6 * (dl_y + 4 * dy)) / a**2 * dy
    return l * w / H, r


def propose(S, mu, dl):
    n = len(S.u)
    c, rho, live = np.full(n, .5 + 0j), np.zeros(n), np.zeros(n, bool)
    live[0] = True
    for _ in range(60):
        m, r = c, rho
        lo, hi, images = np.full((2, n), 1e9), np.full((2, n), -1e9), []
        for j in range(S.runs + 1):
            mm, rr = f_step(m, r, mu, dl, *S.fm[j])
            s, d = S.edges[j]
            on = live[s]
            s, d = s[on], d[on]
            images.append((mm[s], rr[s], d))
            for k, part in enumerate((mm[s].real, mm[s].imag)):
                np.minimum.at(lo[k], d, part - rr[s])
                np.maximum.at(hi[k], d, part + rr[s])
            if j < S.runs:
                m, r = f_step(m, r, mu, dl, *S.fp[j])
        new = hi[0] >= lo[0]
        nc = np.where(new, (lo[0] + hi[0]) / 2 + 1j * (lo[1] + hi[1]) / 2, .5)
        nr = np.zeros(n)
        for mm, rr, d in images:
            np.maximum.at(nr, d, abs(mm - nc[d]) + rr)
        new[0], nc[0], nr[0] = True, .5, 0
        change = max(abs(nc - c).max(), abs(nr - rho).max(), (new != live).max())
        c, rho, live = nc, nr, new
        if not rho.max() < 3:
            return None
        if change < 1e-8:
            break
    if not live.all():
        return None
    rho = rho * 1.001 + 1e-7
    rho[0] = 0
    return c, rho


# ---------------------------------------------------------------- the proof (balls)
def b_step(m, rho, mu, mu0, dl, y, both_plus):
    """The disc |tau-m| <= rho goes into the returned disc for every mu of the arc and every y of the ball.
    None if the half-plane condition of this step is not proved. margin: its proved lower bound."""
    b = y.ball
    k = y.size * rho
    l = mu * b + (1 - 2 * b)
    cm = y.c * m
    w, h = b + cm, l - y.yc2 * m
    if both_plus:
        margin = (h.real - k).lower()
    else:
        margin = (b + ((1 - 2 * b - y.yc2 * m) * mu.conjugate()).real - k).lower()
    a = h.abs_lower()
    if not (margin > 0 and a - k > 0):
        return None
    h2 = a * a
    r = (l * y.c * (l + 2 * b * b)).abs_upper() * rho / (a * (a - k))
    r += (y.yc2 * m * w * b).abs_upper() / h2 * dl
    r += (((mu - 2) * w + l * (1 + y.dc * m)) * h - l * w * ((mu - 2) - y.dyc2 * m)).abs_upper() / h2 * y.rad
    l0 = mu0 * y.mid + (1 - 2 * y.mid)
    z = l0 * (y.mid + y.cm * m) / (l0 - 2 * y.mid * y.cm * m)
    m1 = acb(z.real.mid(), z.imag.mid())
    return m1, (r + (z - m1).abs_upper()).upper(), margin


def prove(S, t0, t1, discs):
    """True and the least margin if the family of discs is proved invariant on pi*[t0,t1] and every condition holds."""
    c = [acb(float(z.real), float(z.imag)) for z in discs[0]]
    rho = [arb(float(x)) for x in discs[1]]
    if not (bool(c[0] == acb(0.5)) and bool(rho[0] == 0)):
        return None
    mid, half = arb(float((t0 + t1) / 2)), arb(float((t1 - t0) / 2))     # exact: dyadic rationals
    e = acb(mid.cos_pi(), mid.sin_pi())
    mu0 = acb(e.real.mid(), e.imag.mid())
    dl = (half * arb.pi() + (e - mu0).abs_upper()).upper()
    mu = acb(arb(mu0.real, dl), arb(mu0.imag, dl))
    least, steps = None, 0
    for i in range(len(S.u)):
        m, r = c[i], rho[i]
        for j in range(S.runs + 1):
            x = b_step(m, r, mu, mu0, dl, S.minus[i][j], False)
            if x is None:
                return None
            least = x[2] if least is None or x[2] < least else least
            steps += 1
            for k in S.next[i][j]:
                if not (x[0] - c[k]).abs_upper() + x[1] <= rho[k]:
                    return None
            if j < S.runs:
                x = b_step(m, r, mu, mu0, dl, S.plus[i][j], j > 0)
                if x is None:
                    return None
                m, r = x[0], x[1]
                least = x[2] if x[2] < least else least
                steps += 1
    return float(least), steps


def cover(families, stop=Q(1, 2**16)):
    todo = [(Q(k, 16), Q(k + 1, 16)) for k in range(15, -1, -1)]
    done = []
    while todo:
        t0, t1 = todo.pop()
        for f, S in enumerate(families):
            t = float((t0 + t1) / 2) * np.pi
            d = propose(S, complex(np.cos(t), np.sin(t)), float(t1 - t0) / 2 * np.pi)
            p = d and prove(S, t0, t1, d)
            if p:
                done.append((t0, t1, f) + p)
                break
        else:
            if t1 - t0 <= stop:
                return done, (t0, t1)
            todo += [((t0 + t1) / 2, t1), (t0, (t0 + t1) / 2)]
    return done, None


def violated(runs):
    """A point of the circle and a step of the word (+^r1,-,+^r2,-,...) at which a condition of the certificate is proved FALSE."""
    for k in range(1, 400):
        t = arb(1) - arb(k) / 20000
        mu = acb(t.cos_pi(), t.sin_pi())
        u, tau, n, last = (0.0, 0.0), acb(0.5), 0, 0
        for b, r in enumerate(runs):
            for s in [1] * r + ([-1] if b < len(runs) - 1 else []):
                n += 1
                u = step_u(u, s)
                y = Y(u)
                l = mu * y.ball + (1 - 2 * y.ball)
                h = l - y.yc2 * tau
                x = h.real if s == 1 and last == 1 else (h * mu.conjugate()).real
                if x < 0:
                    return 'mu = exp(i pi %s), step %d, value %s' % (float(t), n, x.str(5))
                tau, last = l * (y.ball + y.c * tau) / h, s
    return None


def main():
    print('A. Range of u')
    ok = True
    for r in range(R + 1):
        a, b = blocks((-3.0, 0.0), (r,))
        ok = ok and -3 < a and b < 0
    check('every block (+^r,-), r = 0..%d, maps u in [-3,0] into (-3,0)' % R, ok)
    print('B. The circle')
    families = [States(w) for w in (0.1, 0.03)]
    for S in families:
        print('      states: %d leaves, %d short histories' % (len(S.u) - S.short, S.short))
    done, bad = cover(families)
    for t0, t1, f, least, steps in done:
        print('PASS  arc pi*[%s, %s]  states %d  least margin %.3e' % (t0, t1, len(families[f].u), least), flush=True)
    check('no arc left without proof', bad is None, '' if bad is None else 'arc pi*[%s, %s]' % bad)
    done.sort()
    check('the arcs cover [0, pi] without a gap', bool(done) and done[0][0] == 0 and done[-1][1] == 1 and
          all(x[1] == y[0] for x, y in zip(done, done[1:])), '%d arcs, %d steps proved' % (len(done), sum(x[4] for x in done)))
    print('C. Control: the conditions are not true of every word')
    v = violated((26, 26, 26))
    check('a condition is proved false for the word (+^26,-,+^26,-,+^26)', v is not None, v or '')
    print('ALL PASS' if not FAILED else 'FAILED: %d' % len(FAILED))
    return 1 if FAILED else 0


if __name__ == '__main__':
    sys.exit(main())
