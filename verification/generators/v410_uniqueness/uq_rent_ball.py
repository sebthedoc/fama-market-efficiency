"""Second implementation of the box certificates I1-I4 of uniqueness_rent.tex, in ball arithmetic (python-flint, arb, 80 bits).
Written from the formulas of the text; it imports nothing from uq_rent_certificates.py. A quantity is a pair of exact endpoints,
each the lower or upper end of an arb ball that contains the exact result, or None for an infinite upper end.
Every box is decided by one of: a stated constraint fails on the whole box (X), or r F/y > 0 on the whole box (P).
The bound s=(1+n)psi <= 2 of chart (phi,eta) is Lemma uq:lem:stepbound; n' <= N n is not used here.
Usage: uq_rent_ball.py [workers]"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys, time
from multiprocessing import Pool
from flint import arb, ctx
ctx.prec = 80
O, Z = arb(1), arb(0)
class V:
    __slots__ = ('l', 'u')
    def __init__(s, l, u): s.l, s.u = l, u
    def __add__(a, b):
        if not isinstance(b, V): b = V(b, b)
        return V((a.l+b.l).lower(), None if a.u is None or b.u is None else (a.u+b.u).upper())
    __radd__ = __add__
    def __sub__(a, b):             # finite operands only
        if not isinstance(b, V): b = V(b, b)
        return V((a.l-b.u).lower(), (a.u-b.l).upper())
    def __rsub__(a, b): return V((b-a.u).lower(), (b-a.l).upper())
    def __mul__(a, b):
        if not isinstance(b, V): b = V(b, b)
        if a.l >= 0 and b.l >= 0:
            if a.u is None or b.u is None: return V((a.l*b.l).lower(), None)
            return V((a.l*b.l).lower(), (a.u*b.u).upper())
        p = (a.l*b.l, a.l*b.u, a.u*b.l, a.u*b.u)
        return V(min(x.lower() for x in p), max(x.upper() for x in p))
    __rmul__ = __mul__
    def __truediv__(a, b):         # b >= 0
        if not isinstance(b, V): b = V(b, b)
        bl = b.l if b.l > 0 else Z; assert b.l > -1e-15
        if a.l >= 0: return V((a.l/b.u).lower() if b.u is not None else Z, None if (a.u is None or bl == 0) else (a.u/bl).upper())
        assert bl > 0; c = V((O/b.u).lower(), (O/bl).upper()); return a*c
V.__rtruediv__ = lambda a, b: V(b, b)/a
def num(x): return arb(x)
def pos(x): return V(x.l if x.l > 0 else Z, x.u if x.u is None or x.u > 0 else Z)
def cap(x, u): return V(x.l if x.l < u else u, u if x.u is None or x.u > u else x.u)
def sq(x):                         # x >= 0
    x = pos(x); return x*x
def mn(a, b):                      # minimum of upper bounds; None or a non-finite value means no bound
    if a is not None and not a.is_finite(): a = None
    if b is not None and not b.is_finite(): b = None
    return b if a is None else a if b is None else (a if a < b else b)

def mu_max(G, y):
    """upper bound for mu with mu(1+y(mu-1))^2 <= G; None if none is found"""
    if G is None: return None
    g, yl, yu = float(G), float(y.l), float(y.u); lo, hi = 0., max(g, 1.)
    f = lambda m: m*(1+(yl if m > 1 else yu)*(m-1))**2
    for _ in range(60):
        m = (lo+hi)/2
        if f(m) < g: lo = m
        else: hi = m
    m = arb(hi*(1+1e-10)+1e-30).upper(); yy = y.l if m > 1 else y.u
    return m if (m*(1+yy*(m-1))**2).lower() >= G else None

def state(chart, b):
    if chart == 'A':               # (n, 1/N, psi/(1-eta), v)
        n = V(b[0], b[1]); nu = V(b[2], b[3]); p = V(b[4], b[5]); ph = V((O/(1+n.u)).lower(), (O/(1+n.l)).upper())
        y = V((n.l/(1+n.l)).lower(), (n.u/(1+n.u)).upper()); eta = n*nu
        if eta.l >= 1: return None
        eta = cap(eta, O); w = pos(1-eta); psi = w*p; r = w*pos(1-p); s = psi*(1+n); ratio = O/pos(1-p)
    else:                          # (phi, eta, s, v)
        ph = V(b[0], b[1]); eta = V(b[2], b[3]); s = V(b[4], b[5]); y = 1-ph; nu = eta*ph/y; psi = ph*s; r = 1-eta-psi
        if r.u <= 0: return None
        r = pos(r); ratio = pos(1-eta)/r; n = None
    return n, nu, ph, y, eta, psi, s, r, ratio

def common(nu, ph, y, eta, psi, s, r, v):
    """r F/y at n'=n, split as A + ((1-v)/y) B; and P-factor as a function of eta', z (identity S3)"""
    c = 1-nu; h = nu+eta; e1 = 1+eta; hs = h*s/e1
    A = sq(h)-c*hs+(1-2*nu-eta)-sq(c)*r*num(.25)
    B = (h+c*num(.5)+sq(c)*y*num(.25))*(1+v)*r-2*psi+hs
    return c, h, e1, A, B

def desc(chart, b, trap):
    st = state(chart, b)
    if st is None: return 'X'
    n, nu, ph, y, eta, psi, s, r, ratio = st
    if chart == 'B':
        if nu.l > O/3: return 'X'
        nu = cap(nu, (O/3).upper())
    v = V(b[6], b[7]); one_r = pos(1-r)
    small = trap and b[1] <= .125
    if trap and b[1] <= .02 and r.u <= .3: return 'X'                     # left to the corner certificate
    if small and (9*pos(1-v)*(1-2*r)).l > (n*r).u if (small and (1-2*r).l > 0) else False: return 'X'
    kap = O if v.l <= 0 else mn(O, (ph.u/v.l).upper())                     # kappa <= min(1, phi/v)
    ep = (eta+psi).u; ep = ep if ep < 1 else O                             # eta' < 1-r' <= 1-r
    m = None if eta.l <= 0 else (O/eta.l).upper()                          # eta' < 1
    if ratio.u is not None:                                                # n'<=n, or r'/r <= (1-eta)/r
        t = mu_max((ratio.u*ratio.u*kap).upper(), y); m = mn(m, None if t is None else (t if t > 1 else O))
    for _ in range(4):
        va = v*V(O, (1+ep).upper())                                        # r'/r <= vA/(vA r+s), increasing in vA
        S = (va.u/(va.u*r.l+s.l)).upper() if (va.u*r.l+s.l).lower() > 0 else None
        if S is not None:
            if S < 1: return 'X'
            m = mn(m, mu_max((S*S*kap).upper(), y))
        if m is not None:
            ep = mn(ep, (eta.u*m).upper()); g = (1-nu.u*m).lower()
            if g > 0:                                                      # X' <= X
                if (one_r*(pos(1-v)+v*y*g)).l > eta.u: return 'X'
                if (one_r*v*ph*g).l > nu.u: return 'X'
    if m is None: return None
    c, h, e1, A, B = common(nu, ph, y, eta, psi, s, r, v)
    # ((1-v)/y) B from below
    q1 = pos(1-v)
    if B.l >= 0: q = (q1.l/y.u*B.l).lower()
    else:
        qu = None if y.l <= 0 else (q1.u/y.l).upper()
        if m is not None and (1-nu.u*m).lower() >= 0 and one_r.l > 0: qu = mn(qu, (nu.u/ph.l/one_r.l).upper())
        if small and (1-2*r).l > 0: qu = mn(qu, ((1+n)*r/(9*(1-2*r))).u)
        if qu is None: return None
        q = (qu*B.l).lower()
    M = V(m, m); em = cap(eta*M, O); z = 1+y*(m-1)
    Pf = s*(2*nu+em+eta+eta*em-sq(nu))/((1+em)*e1)+v*r*(h*(z+1)+c*num(.5)+sq(c)*num(.25))
    f = A-v*(M-1)*Pf
    if trap:
        k = num(.5); den = r*(1-c*num(.5))+h+c*ph+k*y
        last = mn((O/den.l).upper(), None if one_r.l <= 0 else (n.u/one_r.l).upper())
        f = f+(k-v*k*M*(s/(1+em)+v*r))-V(Z, (k*k*y.u*last).upper())
    return 'P' if (f.l+q).lower() > 0 else None

def asc(b):                         # N = 2
    st = state('A', b)
    if st is None: return 'X'
    n, nu, ph, y, eta, psi, s, r, _ = st; v = V(b[6], b[7])
    if v.l > ph.u: return 'X'
    v = cap(v, ph.u); one_r = pos(1-r)
    if (one_r*(2-nu+n)*ph*ph).l > nu.u: return 'X'                          # psi <= phi theta (1-r)
    ep = O; m = None if eta.l <= 0 else (O/eta.l).upper(); T = None        # T bounds v(mu-1)
    for _ in range(5):
        va = (v.u*(1+ep)).upper(); d = (va*r.l+s.l).lower(); S = O if d <= 0 else mn(O, (va/d).upper())
        G = (S*S*ph.u).upper(); t = (G-v.l).upper(); T = mn(T, t if t > 0 else Z)
        if v.l > 0: m = mn(m, mu_max((G/v.l).upper(), y))
        if m is not None:
            ep = mn(ep, (eta.u*m).upper()); t = (v*V((m-1).lower(), (m-1).upper())).u; T = mn(T, t)
    c, h, e1, A, B = common(nu, ph, y, eta, psi, s, r, v)
    if b[1] <= 1:                                                          # S8
        beta = (18+12*n-13*sq(n)-8*n*sq(n))/(16*(1+n)*(3+2*n)); L = (n*pos(beta)+v*(h+c*num(.5)+sq(c)*y*num(.25))*r).l; Bl = B.l if B.l > L else L
    else: Bl = B.l
    q1 = (1-v).l; ql = (q1/y.u).lower(); ql = ql if ql > 1 else O
    if Bl < 0:
        if y.l <= 0: return None
        q = ((1-v).u/y.l*Bl).lower()
    else: q = (ql*Bl).lower()
    em = V(Z, ep); Pf = s*(2*nu+eta-sq(nu)+em*e1)/((1+em)*e1)+v*r*(2*h+c*num(.5)+sq(c)*num(.25))
    T = T if T > 0 else Z                                                  # n' replaced by max(n',n): F decreases in n'
    Pf = Pf+r*h*y*T; loss = (T*Pf.u).upper()
    return 'P' if (A.l+q-loss).lower() > 0 else None

def corner(b):                      # N = 2, descending, n <= 1/50, r <= 3/10: r F/y >= r Fr + n Fn
    n, r = V(b[0], b[1]), V(b[2], b[3]); ph = O/(1+n); y = V((n.l/(1+n.l)).lower(), (n.u/(1+n.u)).upper()); e = n*num(.5); h = (1+n)*num(.5)
    s = (1+n)*(1-e-r); K1 = sq(1+n)/(2+n); K = 1-K1; q = V(Z, ((1+n)/(9*(1-2*r))).u); v = 1-y*r*q; k1 = (n+r)/(2+n)
    la = ((ph-2*k1+n*sq(k1))/((1+2*y)*sq(1-n*k1))).l; la = la if la > 0 else Z; mu = 1-n*la; em = e*mu; z = 1-y*n*la; k = num(.5)
    B = (h+num(.25)+y/16)*(1+v)*r-2*(1-e-r)+h*s/(1+e)
    P = s*(1+em+e+e*em-num(.25))/((1+em)*(1+e))+v*r*(h*(z+1)+num(.3125))
    Fr = K1*num(.5)-num(.0625)+q*B; Fn = v*la*P-K*num(.5)+k*(la+mu*(k1-e*la*s/((1+e)*(1+em))))-k*k*y/(1-r)
    return 'P' if Fr.l > 0 and Fn.l > 0 else None

def solve(a):
    kind, chart, box, wid, dmax = a; f = {'desc': lambda b: desc(chart, b, False), 'trap': lambda b: desc(chart, b, True), 'asc': asc, 'corner': corner}[kind]
    todo = [([num(x) if not isinstance(x, tuple) else num(x[0])/x[1] for x in box], 0)]; todo = [([x.lower() if i%2 == 0 else x.upper() for i, x in enumerate(todo[0][0])], 0)]
    nb = nx = md = 0; t = time.time()
    while todo:
        b, d = todo.pop(); nb += 1; o = f(b); md = max(md, d)
        if o == 'X': nx += 1
        elif o is None:
            if d >= dmax: return kind, False, nb, nx, d, [float(x) for x in b], time.time()-t
            j = max(range(len(b)//2), key=lambda i: float(b[2*i+1]-b[2*i])/wid[i] if wid[i] else -1.)
            c = ((b[2*j]+b[2*j+1])/2).mid(); l = list(b); u = list(b); l[2*j+1] = c; u[2*j] = c; todo += [(l, d+1), (u, d+1)]
    return kind, True, nb, nx, md, None, time.time()-t

def jobs():
    J = []; T = (1, 3)
    def add(name, kind, chart, cuts, rest, wid, dmax=45):
        for a, b in zip(cuts[:-1], cuts[1:]): J.append((name, (kind, chart, (a, b)+rest, (b-a,)+wid, dmax)))
    for v0, v1 in ((0, .5), (.5, 1)):
        add('I1 descending, N>=3, (n,1/N)', 'desc', 'A', (0, .1, .5, 1, 1.5, 2, 2.5, 3), (0, T, 0, 1, v0, v1), (.34, 1, 1))
        for a, b in ((0, .3), (.3, .6), (.6, .9), (.9, 1)): add('I1 descending, N>=3, (phi,eta)', 'desc', 'B', (0, .25), (a, b, 0, 2, v0, v1), (.3, 2, 1))
        add('I4 ascending, N=2', 'asc', 'A', (0, .02, .1, .3, .6, 1, 1.5, 2), (.5, .5, 0, 1, v0, v1), (0, 1, 1))
        for p0, p1 in ((0, .5), (.5, .75), (.75, 1)):
            add('I2 descending, N=2', 'trap', 'A', (0, .005, .01, .02, .05, .125, .16, .2, .3, .45, .6, .9, 1.2, 1.5, 2), (.5, .5, p0, p1, v0, v1), (0, 1, 1))
    for i in range(20): J.append(('I3 corner, N=2', ('corner', '', (i/1000, (i+1)/1000, 0, .3), (.02, .3), 30)))
    J.append(('I0 self-test, false statement', ('desc', 'A', (.3, .6, .5, .5, 0, 1, 0, 1), (.3, 0, 1, 1), 24)))
    return J
def work(j): return j[0], solve(j[1]), j[1][2]
if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 6; t = time.time(); R = {}; J = jobs(); bad = 0
    with Pool(W) as p:
        for nm, o, bx in p.imap_unordered(work, sorted(J, key=lambda j: j[0] != 'I2 descending, N=2'), chunksize=1):
            c = R.setdefault(nm, [True, 0, 0, 0, 0.]); c[0] &= o[1]; c[1] += o[2]; c[2] += o[3]; c[3] = max(c[3], o[4]); c[4] += o[6]
            if not o[1] and not nm.startswith('I0'): print('   undecided', nm, bx, o[5])
    for nm in sorted(R):
        c = R[nm]; ok = c[0] if not nm.startswith('I0') else not c[0]; bad += not ok
        print('%-34s %s  boxes %7d  discarded by constraints %6d  depth %d  (%.0f s)'%(nm, 'PASS' if ok else 'FAIL', c[1], c[2], c[3], c[4]))
    print('failures: %d   (%.0f s, %d processes)'%(bad, time.time()-t, W))
