"""Control-variate regression of the batch records written by filt.c (standard library only)."""
import sys, struct, math, array

NDI, NRB, NRW, NBD = 40, 6, 5, 5
F_ID, F_RE, F_V, F_BAL, F_C2, F_A, F_E2 = range(7)
F_DI = 7; F_DB = F_DI + NDI; F_DW = F_DB + NRB; F_BD = F_DW + NRW; NF = F_BD + NBD
ID_CTL = list(range(F_DI, F_DI + NDI)) + [F_BD + i for i in range(4)]
RE_CTL = list(range(F_DB, F_DB + NRB + NRW)) + [F_BD + i for i in (0, 1, 2, 4)]


def Fc(kp, a, sig=1.0, Sig=1.0):
    lo, hi = 2 * kp, Sig / (2 * a)
    f = lambda V: sig * math.sqrt(max(Sig - 2 * a * V, 0)) * (1 - math.sqrt(2 * kp / V))
    g = (math.sqrt(5) - 1) / 2
    x, y = lo, hi
    for _ in range(200):
        u, v = y - g * (y - x), x + g * (y - x)
        if f(u) > f(v):
            y = v
        else:
            x = u
    return f((x + y) / 2)


def load(paths, drop=True):
    """rows[b] = list over levels of NF doubles"""
    rows, mults, d = [], None, None
    for p in paths:
        buf = open(p, 'rb').read()
        hdr = struct.unpack_from('8i', buf, 0)
        assert hdr[0] == 0x46494c54 and hdr[3] == NF
        nlev = hdr[1]
        code = hdr[5]
        m = []
        for _ in range(nlev):
            m.append(code % 16); code //= 16
        m = m[::-1]
        dd, Tb = struct.unpack_from('2d', buf, 32)
        assert mults in (None, m) and d in (None, dd)
        mults, d = m, dd
        a = array.array('d'); rec = nlev * NF
        n = (len(buf) - 48) // (8 * rec)
        a.frombytes(buf[48:48 + n * rec * 8])
        for b in range(n):
            row = [a[b * rec + i * NF: b * rec + (i + 1) * NF] for i in range(nlev)]
            # filter breakdown (a handful in 220000 records): the record is dropped at all step sizes
            if drop and any(not all(map(math.isfinite, l)) or not 0.05 < l[F_V] < 25 or abs(l[F_RE]) > 6
                            or abs(l[F_ID]) > 6 or abs(l[F_E2]) > 8 for l in row):
                continue
            rows.append(row)
    return rows, mults, d


def solve(A, b):
    n = len(b); M = [A[i][:] + [b[i]] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c])); M[c], M[p] = M[p], M[c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                Mr, Mc = M[r], M[c]
                for k in range(c, n + 1):
                    Mr[k] -= f * Mc[k]
    x = [0] * n
    for r in range(n - 1, -1, -1):
        x[r] = (M[r][n] - sum(M[r][k] * x[k] for k in range(r + 1, n))) / M[r][r]
    return x


def cv(ys, X):
    """ys: list of target vectors; X: list of control columns with known mean zero.
    Returns [(estimate, se, se_without_cv)]. Intercept of OLS; same X for all targets."""
    n = len(ys[0]); p = len(X)
    mx = [sum(c) / n for c in X]
    Xc = [[v - m for v in c] for c, m in zip(X, mx)]
    sc = [math.sqrt(sum(v * v for v in c) / n) or 1.0 for c in Xc]
    Xc = [[v / s for v in c] for c, s in zip(Xc, sc)]
    mxs = [m / s for m, s in zip(mx, sc)]
    G = [[0.0] * p for _ in range(p)]
    for i in range(p):
        for j in range(i, p):
            G[i][j] = G[j][i] = sum(map(float.__mul__, Xc[i], Xc[j]))
        G[i][i] += 1e-9 * n
    lev = solve(G, mxs) if p else []
    h = 1 / n + sum(a * b for a, b in zip(mxs, lev))
    out = []
    for y in ys:
        my = sum(y) / n
        yc = [v - my for v in y]
        beta = solve(G, [sum(map(float.__mul__, c, yc)) for c in Xc]) if p else []
        est = my - sum(b * m for b, m in zip(beta, mxs))
        res = yc
        for b, c in zip(beta, Xc):
            res = [r - b * v for r, v in zip(res, c)]
        s2 = sum(r * r for r in res) / (n - p - 1)
        out.append((est, math.sqrt(s2 * h), math.sqrt(sum(v * v for v in yc) / (n - 1) / n)))
    return out


def weights(ms, order):
    """extrapolation weights to dt=0: least squares polynomial of given order through levels ms"""
    V = [[m ** j for j in range(order + 1)] for m in ms]
    G = [[sum(r[i] * r[j] for r in V) for j in range(order + 1)] for i in range(order + 1)]
    z = solve(G, [1.0] + [0.0] * order)
    return [sum(a * b for a, b in zip(r, z)) for r in V]


def analyse(paths, a, k, quiet=False, skip=0):
    rows, mults, d = load(paths)
    nl = len(mults); ref = Fc(k / 3, a)
    res = {'batches': len(rows), 'mults': mults, 'd': d, 'Fc': ref, 'lev': [], 'ext': {}}
    col = lambda i, f: [r[i][f] for r in rows]
    for name, tgt, ctl in (('id', F_ID, ID_CTL), ('re', F_RE, RE_CTL)):
        ys = [col(i, tgt) for i in range(nl)]
        # per level: its own controls
        for i in range(nl):
            (e, se, se0), = cv([ys[i]], [col(i, f) for f in ctl])
            res['lev'].append((name, mults[i] * d, (e - ref) * 1e5, se * 1e5, se0 * 1e5))
        orders = [o for o in (1, 2) if o < nl]
        combos = {}
        for o in orders:
            combos['ord%d' % o] = weights(mults, o)
        if nl >= 3:
            combos['fine2'] = weights(mults[:2], 1) + [0.0] * (nl - 2)
        X = [col(i, f) for i in range(nl) for f in ctl]
        for cname, w in combos.items():
            y = [sum(w[i] * r[i][tgt] for i in range(nl)) for r in rows]
            (e, se, se0), = cv([y], X)
            res['ext'][(name, cname)] = ((e - ref) * 1e5, se * 1e5)
    # diagnostics
    for f, nm in ((F_V, 'v'), (F_BAL, 'bal'), (F_C2, 'c2'), (F_A, 'Ex'), (F_E2, 'e2-v')):
        res[nm] = [sum(col(i, f)) / len(rows) for i in range(nl)]
    # realised minus identity, per finest level
    y = [r[0][F_RE] - r[0][F_ID] for r in rows]
    (e, se, _), = cv([y], [col(0, f) for f in ID_CTL + RE_CTL[:-4] + [F_BD + 4]])
    res['re_id'] = (e * 1e5, se * 1e5)
    if not quiet:
        report(res)
    return res


def report(r):
    print('batches %d  dt_base %g  mults %s  Fc %.6f' % (r['batches'], r['d'], r['mults'], r['Fc']))
    for name, dt, e, se, se0 in r['lev']:
        print('  %s dt=%-7g excess*1e5 %9.2f  se %.2f  (no CV %.1f)' % (name, dt, e, se, se0))
    for (name, c), (e, se) in r['ext'].items():
        print('  %s extrap %-5s excess*1e5 %9.2f  se %.2f' % (name, c, e, se))
    print('  v', ['%.5f' % x for x in r['v']], 'Ex', ['%.5f' % x for x in r['Ex']])
    print('  balance', ['%.5f' % x for x in r['bal']], 'e2-v', ['%.5f' % x for x in r['e2-v']])
    print('  realised-identity (finest) *1e5 %.2f se %.2f' % r['re_id'])


if __name__ == '__main__':
    a, k = float(sys.argv[1]), float(sys.argv[2])
    analyse(sys.argv[3:], a, k)
