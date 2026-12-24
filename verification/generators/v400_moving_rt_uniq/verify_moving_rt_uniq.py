"""Verification for moving_rt_uniq.tex. Floating point throughout; no interval certificates.
Run: python3 verify_moving_rt_uniq.py > verify_moving_rt_uniq.out   (4 worker processes)."""
import math
import os
import random
import sys
from multiprocessing import Pool
import numpy as np
from rtu_core import (quantities, fwd, inv, step_data, stationary, manifold, chain_min,
                      exit_code, shoot, path_by_shooting)

CHECKS = [0, 0]


def check(name, ok, detail=''):
    CHECKS[0] += 1
    CHECKS[1] += (not ok)
    print(f"  [{'ok' if ok else 'FAIL'}] {name} {detail}")


def rand_econ(rng, Ns=(1, 1, 2, 3, 6), wide=False):
    N = rng.choice(Ns)
    al2 = 1 - 10 ** rng.uniform(-5, -0.02)
    q = 1 - 10 ** rng.uniform(-5, -0.02)
    chi = 10 ** rng.uniform(-9, 5)
    return (N, al2, q, chi)


# ---------------------------------------------------------------- A: one-step algebra
def taskA(arg):
    seed, n = arg
    rng = random.Random(seed)
    res = dict(states=0, id_dyn=0.0, id_one=0.0, id_kin=0.0, id_cvx=0.0, id_Psi=0.0, id_lin=0.0,
               viol={}, bad_rho=0, bad_y=0, bad_dead=0, bad_n1a=0, bad_n1b=0, bad_cap=0, capstates=0,
               pers=0, pers_fail=0, minratio=9.0, bad_r=0, bad_win=0, auto=0, bad_auto=0, bad_eta=0, bad_iii=0, n_iii=0, bad_p3=0)
    for _ in range(n):
        P = rand_econ(rng)
        N, al2, q, chi = P
        gam = 1 + 10 ** rng.uniform(-5, 7)
        y = rng.uniform(0, N / (N + 1.0))
        s = (gam, y)
        s1 = fwd(P, *s)
        if s1 is None:
            continue
        d = step_data(P, s, s1)
        if d['r1'] >= 1 - 1e-9 or d['psi'] < 1e-9:
            continue
        res['states'] += 1
        K, rho, eta, eta1, r, r1, u1, phi, phi1, vth = (d[k] for k in ('K', 'rho', 'eta', 'eta1', 'r', 'r1', 'u1', 'phi', 'phi1', 'vth'))
        th1 = 1 - s1[1] * (N - 1) / N
        lam = math.sqrt(y * gam * phi)
        lam1 = math.sqrt(s1[1] * s1[0] * phi1)
        Kkin = q * al2 * th1 ** 2 * lam / lam1                      # c_1 theta'^2 lambda/lambda'
        res['id_kin'] = max(res['id_kin'], abs(Kkin / K - 1))
        res['id_one'] = max(res['id_one'], abs((1 - K) - (u1 * (eta + r * (1 - rho)) - eta1)) / max(1, K))
        res['id_dyn'] = max(res['id_dyn'], abs(K * K - al2 * q * rho * th1 ** 2 * u1 * eta / eta1) / max(1, K * K))
        t = r / (1 - eta)
        res['id_cvx'] = max(res['id_cvx'], abs(K - u1 * (1 - eta) * (1 - t + t * rho)) / max(1, K))
        # Psi form: K <= 1  iff  Psi' <= u' Psi ; compare signs through the exact relation
        res['id_Psi'] = max(res['id_Psi'], abs((1 - (eta + r)) - K * (1 - r1) / u1))
        # linear relation in Z = 1/z (units 2 tau = 1): q vth theta' zeta' = (1 - eta) zeta - eta/phi
        z = r * phi; z1 = r1 * phi1
        zeta = 1 / z - 1 / phi; zeta1 = 1 / z1 - 1 / phi1
        res['id_lin'] = max(res['id_lin'], abs(q * vth * th1 * zeta1 - ((1 - eta) * zeta - eta / phi)) / max(1.0, abs(zeta)))
        # explicit one-insider cap
        if N == 1:
            e = al2 * q
            cap = 0.5 * (1 - e * e * q / (1 + math.sqrt(1 - (2 - e) * e * q)) ** 2)
            if y <= cap and s1[1] < 0.5:
                res['capstates'] += 1
                res['bad_cap'] += K > 1
        if K > 1:
            res['viol'][N] = res['viol'].get(N, 0) + 1
            res['bad_rho'] += not (rho > 1)
            res['bad_y'] += not (s1[1] > y)
            res['bad_r'] += not (r1 >= r)
            res['bad_eta'] += not (eta1 > N * eta)
            res['bad_iii'] += not (phi1 < al2 * q * q * vth * th1 ** 4)
            if N >= 2:
                res['bad_dead'] += not (eta1 >= 1)
            else:
                Pq = q * vth
                res['bad_n1a'] += not (phi1 ** 2 < Pq * (1 - 2 * y))
                res['bad_n1b'] += not (s1[1] * phi1 < al2 * q * Pq * y)
                e = al2 * q; b = s1[1]
                res['bad_win'] += not (Pq > phi1 * (e + b) / e and b > 1 - e * Pq)
                if b < 0.5:
                    g2 = al2 * phi1 * s1[0] + 1.0
                    P2 = q * (g2 - 1.0) / g2
                    lowP2 = e * e * phi1 / (e * e * phi1 + b * (e - phi1))
                    res['bad_win'] += not (P2 > lowP2)
                    if -(4 * e ** 3 + 1) * b * b + (4 * e ** 3 + e * e - e + 1) * b - e * e >= 0:
                        res['auto'] += 1
                        res['bad_auto'] += not (e * P2 * b > 0.25)
                if d['psi1'] > 0:
                    res['n_iii'] += 1
                    res['bad_p3'] += not (1 - 2 * y < e * e * Pq / (1 + math.sqrt(1 - (2 - e) * e * Pq)) ** 2)
                    s2 = fwd(P, *s1)
                    d2 = step_data(P, s1, s2)
                    res['pers'] += 1
                    res['pers_fail'] += not (d2['K'] > 1)
                    res['minratio'] = min(res['minratio'], (d2['K'] - 1) / (K - 1))
    return res


# ---------------------------------------------------------------- B: all solutions on the stable manifold
def taskB(arg):
    seed, n = arg
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        P = rand_econ(rng, Ns=(1, 1, 1, 2, 2, 3, 4, 6, 10, 25))
        try:
            orbs, st, w, changes = manifold(P)
        except Exception as ex:
            out.append((P, 'err', repr(ex)))
            continue
        mK = -9.0; mr = -9.0; hm = 9.0; npts = 0
        for o in orbs:
            if len(o) < 3:
                continue
            Ks = []
            for a, b in zip(o[:-1], o[1:]):
                d = step_data(P, a, b)
                Ks.append(d['K']); mr = max(mr, d['rho'] - 1)
            mK = max(mK, max(Ks) - 1); hm = min(hm, chain_min(Ks)); npts += len(o)
        out.append((P, 'ok', mK, mr, hm, tuple(w), changes, npts, st))
    return out


# ---------------------------------------------------------------- D: uniqueness evidence
def taskD1(arg):
    seed, n = arg
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        P = rand_econ(rng, Ns=(1, 2, 3, 6))
        N = P[0]
        try:
            st, changes = stationary(P)
        except Exception:
            continue
        for gam1 in (1 + 1e-3, st[0], 1 + (st[0] - 1) * 30, 1 + (st[0] - 1) * 3000):
            ym = N / (N + 1.0)
            grid = sorted(set([ym * i / 121 for i in range(1, 121)] + [ym * 10 ** (-k / 4) for k in range(1, 40)]
                              + [ym * (1 - 10 ** (-k / 4)) for k in range(1, 49)]))
            codes = [exit_code(P, gam1, yy, st[1], steps=1500) for yy in grid]
            nz = [c for c in codes if c != 0]
            up = sum(1 for a, b in zip(nz[:-1], nz[1:]) if a < 0 < b)
            down = sum(1 for a, b in zip(nz[:-1], nz[1:]) if a > 0 > b)
            out.append((P, gam1, up, down, codes.count(0)))
    return out


def taskD2(arg):
    seed = arg
    rng = random.Random(seed)
    N = rng.choice((1, 2, 3))
    al2 = rng.uniform(0.3, 0.95); q = rng.uniform(0.3, 0.95)
    g0 = 10 ** rng.uniform(-1, 2)
    gam1 = al2 * g0 + 1
    rows = []
    for chi in [10 ** x for x in np.linspace(-4, 3, 9)]:
        P = (N, al2, q, chi)
        st, _ = stationary(P)
        Tn = min(int(math.ceil(math.log(1e-9) / math.log(q))), 72)
        path = path_by_shooting(P, gam1, st[1], Tn)
        eta = [yy / (N * (1 - yy)) for _, yy in path]
        av = (1 - q) * sum(q ** t * e for t, e in enumerate(eta)) + q ** Tn * (st[1] / (N * (1 - st[1])))
        rows.append((chi, chi * av))          # k = (N iota/2) * chi * av{eta}
    return (N, al2, q, g0, rows)


def partC():
    print("C. Counterexample to the gap certificate (G1) with a moving fundamental")
    # primitives: N=1, Delta=1, a=ln2/2 (alpha^2=1/2), nu=-ln 0.999, sigma=1, Sigma/(2a)-s=2 (iota=1), tau=5e-5, g0=1e5
    P = (1, 0.5, 0.999, 4 * (5e-5) ** 2)
    st, changes = stationary(P)
    gam1 = 0.5 * 1e5 + 1
    path = path_by_shooting(P, gam1, st[1], 14, block=4)
    rhos = []; Ks = []
    for a, b in zip(path[:-1], path[1:]):
        # consistency of the re-shot path with the map
        d = step_data(P, a, b); rhos.append(d['rho']); Ks.append(d['K'])
    resid = max(abs(fwd(P, *a)[1] - b[1]) for a, b in zip(path[:-1], path[1:]))
    i = int(np.argmax(rhos))
    print(f"   shooting: largest rho_t - 1 = {max(rhos)-1:+.9f} at t = {i+1} (gamma_t = {path[i][0]:.4f}, y_t = {path[i][1]:.8f}, y_t+1 = {path[i+1][1]:.8f}); "
          f"largest 4kappa_t - 1 = {max(Ks)-1:+.6f}; re-shooting mismatch {resid:.1e}")
    check('C1 (G1) fails on the solution: rho_t > 1', max(rhos) - 1 > 1e-3)
    check('C2 kappa_t <= 1/4 on the same path', max(Ks) < 1)
    check('C3 agreement with the block-Newton solver of the earlier edition (stored: +0.0013878074 at t = 5, y = 0.2920998777, 0.2962685632)',
          abs(max(rhos) - 1 - 0.0013878074) < 2e-8 and i == 4 and abs(path[4][1] - 0.2920998777) < 2e-8 and abs(path[5][1] - 0.2962685632) < 2e-8)
    orbs, st2, w, ch = manifold(P, nstart=150)
    mr = -9; mK = -9; hm = 9; glo = 1e99; ghi = 0
    for o in orbs:
        Ko = []
        for a, b in zip(o[:-1], o[1:]):
            d = step_data(P, a, b); Ko.append(d['K'])
            if d['rho'] > 1:
                glo = min(glo, a[0]); ghi = max(ghi, a[0])
            mr = max(mr, d['rho'] - 1)
        mK = max(mK, max(Ko) - 1); hm = min(hm, chain_min(Ko))
    print(f"   manifold: sup(rho - 1) = {mr:+.7f}, violated for gamma_t between {glo:.1f} and {ghi:.1f} (iota = 1; stationary gamma = {st[0]:.4f}); "
          f"sup(4kappa - 1) = {mK:+.5f}; smallest pivot {hm:.4f}")
    check('C4 manifold confirms the violation and Q < 0', mr > 1e-3 and mK < 0 and hm > 0.5)
    # rent k of the counterexample and the largest cost parameter with a violation
    eta_st = st[1] / (1 - st[1])
    long = path_by_shooting(P, gam1, st[1], 60, block=4)
    av = (1 - 0.999) * sum(0.999 ** t * (yy / (1 - yy)) for t, (_, yy) in enumerate(long)) + 0.999 ** 60 * eta_st
    k = 2 * (5e-5) ** 2 * av
    gbar0 = (1 - 0.999) * sum(0.999 ** t * (2 + (gam1 - 2) * 0.5 ** t) for t in range(40000))
    print(f"   capacity rent of the counterexample: k = {k:.4e}  (T = 1/(2 tau Delta) = 1e4; no-trade bound gammabar0/2 = {gbar0/2:.4f})")

    def sup_rho(chi):
        o2, *_ = manifold((1, 0.5, 0.999, chi), nstart=6)
        return max(step_data((1, 0.5, 0.999, chi), a, b)['rho'] for o in o2 for a, b in zip(o[:-1], o[1:])) - 1
    lo, hi = 1e-2, 10.0
    for _ in range(40):
        mid = math.sqrt(lo * hi)
        if sup_rho(mid) > 0:
            lo = mid
        else:
            hi = mid
    print(f"   (G1) fails on some solution for chi < {lo:.4f}, that is tau < {math.sqrt(lo)/2:.4f} (T > {1/math.sqrt(lo):.3f}) in this economy")
    check('C5 threshold located', 0.05 < lo < 5)
    print("   region of violation, one insider, chi = 1e-6: sup(rho - 1) on the manifold")
    for q in (0.99, 0.999, 0.9999):
        row = []
        for al2 in (0.1, 0.3, 0.5, 0.7, 0.9):
            Pq = (1, al2, q, 1e-6)
            o2, *_ = manifold(Pq, nstart=60)
            row.append(max(step_data(Pq, a, b)['rho'] for o in o2 for a, b in zip(o[:-1], o[1:])) - 1)
        print(f"     q = {q}: " + "  ".join(f"al2={a}: {v:+.2e}" for a, v in zip((0.1, 0.3, 0.5, 0.7, 0.9), row)))
    # optional cross-check with the Newton solver of the earlier edition, if a copy is present in ref/
    if os.path.exists(os.path.join('ref', 'jbs_core.py')):
        sys.path.insert(0, 'ref')
        from jbs_core import Econ, Transition
        from rt_core import path_objects, certificates
        a = math.log(2) / 2
        E = Econ(a, 6 * a, 1.0, 1.0, -math.log(0.999), 0.0, 1.0)
        tr = Transition(E, 1, 1.0, 1e5, K=3000)
        stt = tr.stats(5e-5)
        c = certificates(E, 1, path_objects(E, 1, stt, tr.io))
        print(f"   block-Newton solver: residual {stt['res']:.1e}, (G1) margin {c['gap']:+.10f}, 4kappa-1 {c['wor']:+.6f}, smallest pivot {c['hmin']:.4f}")
        check('C6 live cross-check with the block-Newton solver', abs(c['gap'] - (max(rhos) - 1)) < 2e-8 and stt['res'] < 1e-12)


if __name__ == '__main__':
    pool = Pool(4)
    jA = pool.map_async(taskA, [(100 + s, 110000) for s in range(8)], chunksize=1)
    jB = pool.map_async(taskB, [(200 + s, 110) for s in range(12)], chunksize=1)
    jD1 = pool.map_async(taskD1, [(300 + s, 10) for s in range(8)], chunksize=1)
    jD2 = pool.map_async(taskD2, list(range(400, 412)), chunksize=1)

    print("A. One-step identities and implications on random admissible states")
    A = jA.get()
    tot = sum(r['states'] for r in A)
    print(f"   states: {tot}")
    for key, nm in (('id_kin', 'K = c1 theta^2 lambda/lambda\' (Bayes form)'), ('id_one', '1 - K = u\'[eta + r(1-rho)] - eta\''),
                    ('id_dyn', 'K^2 = alpha^2 q rho theta\'^2 u\' eta/eta\''), ('id_cvx', 'K = K0 (1 - t + t rho)'),
                    ('id_Psi', 'psi = K (1-r\')/u\''), ('id_lin', 'linear relation for zeta')):
        v = max(r[key] for r in A)
        check(f'A identity {nm}', v < 1e-6, f'max rel. residual {v:.1e}')
    viol = {}
    for r in A:
        for N, c in r['viol'].items():
            viol[N] = viol.get(N, 0) + c
    print(f"   states with K > 1 by number of insiders: {dict(sorted(viol.items()))}")
    check('A K > 1 implies rho > 1 (lemma on what a violation forces)', sum(r['bad_rho'] for r in A) == 0)
    check('A K > 1 implies y\' > y (lemma on what a violation forces)', sum(r['bad_y'] for r in A) == 0)
    check('A K > 1 implies r\' >= r', sum(r['bad_r'] for r in A) == 0)
    check('A N >= 2: K > 1 implies eta\' >= 1 (scalar bound theorem for N >= 2)', sum(r['bad_dead'] for r in A) == 0)
    check('A N = 1: K > 1 implies phi\'^2 < q vth (1-2y)', sum(r['bad_n1a'] for r in A) == 0)
    check('A N = 1: K > 1 iff-part y\' phi\' < alpha^2 q^2 vth y', sum(r['bad_n1b'] for r in A) == 0)
    check('A K > 1 implies eta\' > N eta', sum(r['bad_eta'] for r in A) == 0)
    check('A N = 1: K > 1 implies q vth > phi\'(e+y\')/e, y\' > 1 - e q vth, and the lower bound on q vth\'', sum(r['bad_win'] for r in A) == 0)
    check('A K > 1 implies phi\' < alpha^2 q^2 vth theta\'^4', sum(r['bad_iii'] for r in A) == 0)
    n3 = sum(r['n_iii'] for r in A)
    check(f'A N = 1: K > 1 and next state admissible implies the bound on 1 - 2y ({n3} states)', sum(r['bad_p3'] for r in A) == 0 and n3 > 0)
    na = sum(r['auto'] for r in A)
    check(f'A N = 1: automatic persistence, e q vth\' y\' > 1/4 when g_e(y\') >= 0 ({na} states)', sum(r['bad_auto'] for r in A) == 0 and na > 0)
    cs = sum(r['capstates'] for r in A)
    check(f'A N = 1: K <= 1 below the explicit cap y^sharp ({cs} states with y\' < 1/2)', sum(r['bad_cap'] for r in A) == 0)
    pers = sum(r['pers'] for r in A); pf = sum(r['pers_fail'] for r in A); mr = min(r['minratio'] for r in A)
    check(f'A N = 1: violation persists on {pers} three-batch states', pf == 0, f'failures {pf}, smallest (K_t+1 - 1)/(K_t - 1) = {mr:.4f}')
    # polynomial inequality of the scalar bound theorem for N >= 2
    worst = min(math.sqrt(N) * (1 + N * x) - (1 + x) ** 2 for N in range(2, 201) for x in np.linspace(0, 1, 2001))
    check('A sqrt(N)(1+Nx) > (1+x)^2 on [0,1], N = 2..200', worst > 0, f'min {worst:.4f}')

    print("B. Every solution: scan of the stable manifold in random economies")
    B = [r for rr in jB.get() for r in rr]
    ok = [r for r in B if r[1] == 'ok']
    print(f"   economies: {len(B)}, solved: {len(ok)}, manifold points: {sum(r[7] for r in ok)}")
    check('B all economies solved', len(ok) == len(B), str([r for r in B if r[1] != 'ok'][:3]))
    check('B stationary state unique on the grid (one sign change)', all(r[6] == 1 for r in ok))
    check('B stationary state is a saddle with 0 < mu_s < 1 < mu_u', all(0 < min(r[5]) < 1 < max(r[5]) for r in ok))
    for grp, nm in (((1,), 'N = 1'), ((2, 3, 4, 6, 10, 25), 'N >= 2')):
        sel = [r for r in ok if r[0][0] in grp]
        mK = max(r[2] for r in sel); mrho = max(r[3] for r in sel); hm = min(r[4] for r in sel)
        nG = sum(r[3] > 0 for r in sel)
        print(f"   {nm}: {len(sel)} economies, sup(4kappa-1) = {mK:+.3e}, sup(rho-1) = {mrho:+.3e}, (G1) fails in {nG}, smallest pivot {hm:.4f}")
        check(f'B {nm}: kappa_t <= 1/4 on every manifold orbit', mK < 0)
        check(f'B {nm}: tridiagonal test positive', hm > 0.5)
    check('B (G1) fails in some one-insider economy', sum(r[3] > 0 for r in ok if r[0][0] == 1) > 0)
    # forward shooting against the manifold on a few economies
    rng = random.Random(77); dev = 0.0
    for _ in range(6):
        r = rng.choice(ok); P = r[0]
        orbs, st, w, ch = manifold(P, nstart=1)
        for o in orbs:
            if len(o) > 6:
                j = len(o) // 2
                ysh = shoot(P, o[j][0], st[1], steps=3000)
                dev = max(dev, abs(ysh / o[j][1] - 1))
    check('B forward shooting reproduces manifold points', dev < 1e-6, f'max rel. deviation {dev:.1e}')

    partC()

    print("D. Uniqueness: numerical evidence")
    D1 = [r for rr in jD1.get() for r in rr]
    check(f'D single crossing in y_1 ({len(D1)} pairs (economy, gamma_1), 207 initial shares each)',
          all(r[2] == 1 and r[3] == 0 for r in D1), f"undecided orbits per scan: max {max(r[4] for r in D1)}")
    D2 = jD2.get()
    mono = True; minstep = 9.0
    for N, al2, q, g0, rows in D2:
        ks = [k for _, k in rows]
        mono &= all(b > a for a, b in zip(ks[:-1], ks[1:]))
        minstep = min(minstep, min(b / a for a, b in zip(ks[:-1], ks[1:])))
    check(f'D rent k increasing in the cost parameter on {len(D2)} economies x 9 values of chi', mono, f'smallest ratio of consecutive rents {minstep:.3f}')
    pool.close()
    print(f"\nchecks: {CHECKS[0]}, failures: {CHECKS[1]}")
    sys.exit(1 if CHECKS[1] else 0)
