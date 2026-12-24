#!/usr/bin/env python3
"""
inner_g4_window.py: items 2 and 3 of Certificate 8.24, with the sanction of the window calibration.
Replaces solve_finite_H_tangency_iv (verify_g4_h2o3_fixed.py) and solve_finite_H_tangency_exact_iv (repro_w104_g4.py).
 Item 3: for H = 159, 160 and for all H >= H0, enclosures of (alpha, kappa, z), of the two saddle
         equations and of the gradient of D at the recommended strategy.
 Item 2: for all H >= H0, the largest eigenvalue of the Hessian matrix of D is below -target on the box
         of half-width r0 + 1e-30 around (l, I_0).
 Constants: bounds K_G, K_Q for the second derivatives of G and of Q = E - 2aL^2/(1-L^2) over 2T, and the two
         inequalities with which the proof absorbs the difference between I and the window parameter I'.
Exit code 0 only if every check passes.
"""
import sys
sys.dont_write_bytecode = True
import argparse, json, os, time
from g4_window import *


def tangency(P, S, X):
    F1, F2, *_ = saddle_F_and_J_iv(S["alp_iv"], S["kap_iv"], P["B_iv"], X["A0"], X["K"], X["al0"], X["s2"],
                                   need_J=False, target_exp=26)
    L, I = P["l_v_iv"], P["I_v0_iv"]
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]
    sq = iv.sqrt(ka * ka + 4 * kb2)
    _, p1, p2, _ = eval_p_only_derivs_iv((sq + ka) / 2, (sq - ka) / 2, P["rhs_iv"], target_exp=26)
    g = []
    for cr, cd, gG in ((P["c_r1"], P["c_d1"], P["G_L"]), (P["c_r2"], P["c_d2"], iv.mpf(0))):
        t = kb * cr + ka * cd
        h = (ka * t + 2 * kb2 * cd) / sq
        g.append(gG - P["z_B_iv"] * (p1 * (h + t) / 2 + p2 * (h - t) / 2))
    gL, gI = G_grad(L, I, *payoff(L, I, P), P)
    ok = all(lo(q) <= 0 <= hi(q) for q in (F1, F2, g[0], g[1], gL - P["G_L"], gI))
    return ok, dict(F1=F1, F2=F2, grad_L=g[0], grad_I=g[1])


def hessian(P, r, target, max_leaves, limit=None):
    l, I0 = P["l_v_iv"], P["I_v0_iv"]
    stack = [(lo(l) - r, hi(l) + r, lo(I0) - r, hi(I0) + r)]
    n = leaves = opened = 0
    top = mp.mpf("-inf")
    while stack:
        n += 1
        if leaves >= max_leaves or (limit and n > limit):
            opened += len(stack)
            break
        l0, l1, i0, i1 = stack.pop()
        h = eval_hess_D_ub_centered_iv(iv.mpf([l0, l1]), iv.mpf([i0, i1]), P, target_exp=4)
        if h is not None:
            A, B, C = (iv.mpf(h[0].b), iv.mpf(abs(h[1]).b), iv.mpf(h[2].b))
            e = ((A + C + iv.sqrt((A - C) ** 2 + 4 * B * B)) / 2).b      # monotone in A, B, C
            if e < -target:
                leaves += 1
                top = max(top, mp.mpf(e))
                continue
        if max(l1 - l0, i1 - i0) <= mp.mpf("1e-6"):
            opened += 1
            continue
        if l1 - l0 >= i1 - i0:
            m = (l0 + l1) / 2
            stack += [(m, l1, i0, i1), (l0, m, i0, i1)]
        else:
            m = (i0 + i1) / 2
            stack += [(l0, l1, m, i1), (l0, l1, i0, m)]
    return leaves, opened, top, n


def constants(P, r):
    """K_G: bound of the norm of Hess G; K_Q: Q <= K_Q |delta|^2 on the box (16 x 16 sub-boxes)"""
    l, I0, a, T = P["l_v_iv"], P["I_v0_iv"], P["a_iv"], P["T_iv"]
    P0 = dict(P, z_B_iv=iv.mpf(0))
    kg = kq = mp.mpf(0)
    n = 16
    for i in range(n):
        for j in range(n):
            L = l + iv.mpf([-r + 2 * r * i / n, -r + 2 * r * (i + 1) / n]) + iv.mpf([-1, 1]) * mp.mpf("1e-35")
            I = I0 + iv.mpf([-r + 2 * r * j / n, -r + 2 * r * (j + 1) / n]) + iv.mpf([-1, 1]) * mp.mpf("1e-35")
            h = eval_hess_D_ub_centered_iv(L, I, P0, target_exp=4)
            assert h is not None
            g0 = -(a / T) * (2 + 6 * iv_sq(L)) / (1 - iv_sq(L)) ** 3
            kg = max(kg, mp.mpf((abs(h[0]) + 2 * abs(h[1]) + abs(h[2])).b))
            kq = max(kq, mp.mpf(((abs(g0 - h[0]) + 2 * abs(h[1]) + abs(h[2])) / 2).b))
    return kg, kq


def absorb(P, H, r, lam, kg, kq):
    """|I'-I| <= eps (||rho|| + |L-l|); both coefficients of the inner argument must be negative"""
    a, d, l, T = P["a_iv"], P["d_v_iv"], P["l_v_iv"], P["T_iv"]
    x = H / 2
    Lm = l + iv.mpf(r)
    slope = 4 * a * Lm / (1 - Lm * Lm) ** 2                      # d' = a(1+L^2)/(1-L^2)
    eps = iv.exp(-d * x) * (2 * iv.sqrt(1 / (2 * a)) / d + 1 / d + l * slope * (x / d + 1 / (d * d)))
    th = iv.mpf(lam) / (16 * iv.mpf(kq))
    KG, KQ = iv.mpf(kg), iv.mpf(kq)
    c1 = -iv.mpf(lam) / 2 + 2 * th * KQ + KG * (2 * eps + 2 * eps ** 2) + 4 * th * KQ * eps ** 2
    c2 = -th / (2 * T) + KG * (eps + 2 * eps ** 2) + 4 * th * KQ * eps ** 2
    return eps, c1, c2, c1.b < 0 and c2.b < 0


def compare(path, res):
    """Differences from the record of the superseded equations. For information only: no result uses it."""
    if not os.path.exists(path):
        return "record not found, not compared: " + path
    r = json.load(open(path))["H2_O3_fixed"]["fix_b_krawczyk_and_2nd_partials"]
    new = res["tangency"]["H=160"]
    return {k: mp.nstr(mp.mpf(new[k]) - mp.mpf(r[q][0]), 4)
            for k, q in (("alpha", "alpha_B_star_H"), ("kappa", "kappa_star_H"), ("z", "z_B_star_H"))}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--H0", default="100")
    ap.add_argument("--r0", default="0.001")
    ap.add_argument("--target", default="100")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--record", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "records",
                                                     "w104_g4_h2o3_fixed.json"))
    ap.add_argument("--out", default="inner_g4_window.json")
    a = ap.parse_args()
    t0 = time.time()
    res, ok = {"program": "inner_g4_window.py", "tangency": {}}, True
    n = lambda q, k=30: mp.nstr(mp.mpf(q), k)
    for H, uni in (("160", False), ("159", False), (a.H0, True)):
        P, S, X = window_setup(iv.mpf(H), uni)
        good, g = tangency(P, S, X)
        ok &= bool(good)
        res["tangency"][("H>=" if uni else "H=") + H] = dict(
            alpha=n(iv_mid(S["alp_iv"])), kappa=n(iv_mid(S["kap_iv"])), z=n(iv_mid(S["z_B_iv"])),
            krawczyk_contraction=n(S["krawczyk_rho"], 6), contains_zero=bool(good),
            **{k: [n(lo(q), 4), n(hi(q), 4)] for k, q in g.items()})
    r = mp.mpf(a.r0) + mp.mpf("1e-30")
    leaves, opened, top, ev = hessian(P, r, mp.mpf(a.target), 60000, a.limit)
    good = opened == 0 and leaves > 0 and top < -mp.mpf(a.target)
    ok &= bool(good)
    res["hessian"] = dict(H=">= " + a.H0, leaves=leaves, evaluated=ev, OPEN=opened, largest_eigenvalue=n(top, 18), PASS=bool(good))
    kg, kq = constants(P, r)
    eps, c1, c2, good = absorb(P, iv.mpf(a.H0), r, mp.mpf(a.target), kg, kq)
    good = good and hi(P["eta"]) < mp.mpf("1e-30")        # B+ contains (L, I') for every (L, I) in B
    ok &= bool(good)
    res["absorption"] = dict(K_G=n(kg, 6), K_Q=n(kq, 6), eps=n(eps.b, 4), coefficient_delta=n(c1.b, 6), coefficient_rho=n(c2.b, 6), PASS=bool(good))
    res["difference_from_superseded_record_H160"] = compare(a.record, res)
    res.update(PASS=bool(ok), limited=bool(a.limit), seconds=round(time.time() - t0, 1))
    print(json.dumps(res, indent=1))
    json.dump(res, open(a.out, "w"), indent=1)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
