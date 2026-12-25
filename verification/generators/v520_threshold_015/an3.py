"""Records of filt3.c. Control variates fitted level by level (each step size on its own controls), then extrapolated."""
import glob, math, struct, array, os
import importlib.util

spec = importlib.util.spec_from_file_location('an', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'an.py'))
an = importlib.util.module_from_spec(spec)
spec.loader.exec_module(an)
solve, weights, Fc = an.solve, an.weights, an.Fc

NDI, NRB, NRW, NBD, NR2 = 40, 6, 5, 5, 16
F_ID, F_RE, F_V, F_BAL, F_C2, F_A, F_E2 = range(7)
F_DI = 7
F_DB = F_DI + NDI
F_DW = F_DB + NRB
F_BD = F_DW + NRW
F_R2 = F_BD + NBD
NF = F_R2 + NR2
ID_CTL = list(range(F_DI, F_DI + NDI)) + [F_BD + i for i in range(4)]
OLD_CTL = list(range(F_DI, F_DI + 22)) + [F_BD + i for i in range(4)]        # the first report's controls
RE_CTL = list(range(F_DB, F_DB + NRB + NRW)) + [F_BD + i for i in (0, 1, 2, 4)] + list(range(F_R2, F_R2 + NR2))


def load(paths):
    """{'c': cols[level][field] over records, 'dt', 'n', 'dropped'}; broken records dropped at all levels"""
    cols, dts, dropped, n = None, None, 0, 0
    for p in sorted(paths):
        buf = open(p, 'rb').read()
        hdr = struct.unpack_from('8i', buf, 0)
        assert hdr[0] == 0x46494c54 and hdr[3] == NF, p
        nlev = hdr[1]
        code = hdr[5]
        m = []
        for _ in range(nlev):
            m.append(code % 16)
            code //= 16
        m = m[::-1]
        d = struct.unpack_from('d', buf, 32)[0]
        assert dts in (None, [x * d for x in m])
        dts = [x * d for x in m]
        a = array.array('d')
        rec = nlev * NF
        k = (len(buf) - 48) // (8 * rec)
        a.frombytes(buf[48:48 + k * rec * 8])
        if cols is None:
            cols = [[array.array('d') for _ in range(NF)] for _ in range(nlev)]
        for b in range(k):
            base = b * rec
            bad = False
            for i in range(nlev):
                r = a[base + i * NF: base + (i + 1) * NF]
                if (not all(map(math.isfinite, r)) or not 0.05 < r[F_V] < 25 or abs(r[F_RE]) > 6
                        or abs(r[F_ID]) > 6 or abs(r[F_E2]) > 8):
                    bad = True
            if bad:
                dropped += 1
                continue
            n += 1
            for i in range(nlev):
                for f in range(NF):
                    cols[i][f].append(a[base + i * NF + f])
    return {'c': cols, 'dt': dts, 'n': n, 'dropped': dropped}


def adjust(y, X, fit=None):
    """y - beta.X with beta fitted by least squares on the records in `fit` (default all)."""
    idx = range(len(y)) if fit is None else fit
    m = len(idx)
    mx = [sum(c[i] for i in idx) / m for c in X]
    my = sum(y[i] for i in idx) / m
    Xc = [[c[i] - mu for i in idx] for c, mu in zip(X, mx)]
    sc = [math.sqrt(sum(v * v for v in c) / m) or 1.0 for c in Xc]
    Xc = [[v / s for v in c] for c, s in zip(Xc, sc)]
    p = len(X)
    G = [[0.0] * p for _ in range(p)]
    for i in range(p):
        for j in range(i, p):
            G[i][j] = G[j][i] = sum(map(float.__mul__, Xc[i], Xc[j]))
        G[i][i] += 1e-10 * m
    yc = [y[i] - my for i in idx]
    beta = solve(G, [sum(map(float.__mul__, c, yc)) for c in Xc])
    out = list(y)
    for b, s, c in zip(beta, sc, X):
        b /= s
        out = [o - b * v for o, v in zip(out, c)]
    return out


def residuals(data, target=F_ID, ctl=ID_CTL):
    return [adjust(data['c'][i][target], [data['c'][i][f] for f in ctl]) for i in range(len(data['dt']))]


def crossfit(data, target=F_ID, ctl=ID_CTL):
    """beta from one half of the records applied to the other half, and vice versa (no own-fit bias)"""
    out = []
    for i in range(len(data['dt'])):
        y = data['c'][i][target]
        X = [data['c'][i][f] for f in ctl]
        n = len(y)
        a = adjust(y, X, range(0, n, 2))
        b = adjust(y, X, range(1, n, 2))
        out.append([b[k] if k % 2 == 0 else a[k] for k in range(n)])
    return out


def stat(z):
    n = len(z)
    m = sum(z) / n
    return m, math.sqrt(sum((v - m) ** 2 for v in z) / (n - 1) / n)


def combine(res, w):
    return [sum(wi * r[k] for wi, r in zip(w, res) if wi) for k in range(len(res[0]))]
