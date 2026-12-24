#!/usr/bin/env python3
"""
outer_g4_window.py: item 1 of Certificate 8.24, with the sanction of the window calibration.
Replaces repro_g4_m_outer.py and the transfer in repro_g4_h159_h160.py.
Every cell outside the box of half-width r0 around (l, I_0) is excluded: no member of the class,
profit below the sanction, or D < 0, where
   D(L, I) = G(L, I) - z (p(C, V) - p0),   C, V taken at (L, I + eta),  |eta| <= e^{-dH/2} const.
With --uniform (default) the parameters are enclosed for all horizons H >= H0.
Exit code 0 only if no cell is undecided.  Usage: python3 outer_g4_window.py [--H0 100] [--limit N]
"""
import sys
sys.dont_write_bytecode = True
import argparse, json, time
from g4_window import *


def D_upper(l0, l1, i0, i1, P):
    """class of the cell and an upper bound of D (None if not bounded)"""
    L, I = iv.mpf([l0, l1]), iv.mpf([i0, i1])
    P11, P12, P22, det = payoff(L, I, P)
    if P11.b <= 0 or P22.b <= 0 or det.b <= 0:
        return "INFEAS_P", None
    T, J0, z, p0 = P["T_iv"], P["J_0_iv"], P["z_B_iv"], P["p0_iv"]
    pos = P11.a > 0 and P22.a > 0 and det.a > 0
    G = None
    if P11.a > 0:
        E = 2 * P["a_iv"] * iv_sq(L) / (1 - iv_sq(L))
        # strict: L - E/(2T) < theta = J0 - B
        if (L - E / (2 * T) - P["th_iv"]).b < 0:
            return "PROFIT_BELOW_B", None
        w = iv_sq(P11 * I - P12 * L)
        E = E + iv.mpf((iv.mpf(w.a) / (iv.mpf(P11.b) * iv.mpf(det.b))).a)      # lower bound of E is what counts
        G = L - E / (2 * T) - J0
        if (L - E / (2 * T) - P["th_iv"]).b < 0:
            return "PROFIT_BELOW_B", None
    dd, ds, q = spectrum(L, I + P["eta"], P)
    if dd.b <= 0 or ds.b <= 0:
        return "INFEAS_SIG", None
    if G is None or not pos or q is None:
        return "?", None
    r, t, sq, q1, q2 = q
    # (a) corner bound
    a1, b2, rb = iv.mpf(q1.a), iv.mpf(q2.b), iv.mpf(P["rhs_iv"].b)
    pl = iv.sqrt(a1) * eval_I_basis_iv(a1, b2, rb, ms=(1,), ns=(0,), target_exp=4)[(1, 0)]
    best = (iv.mpf(G.b) - z * (iv.mpf(pl.a) - p0)).b
    if best < 0 or max(l1 - l0, i1 - i0) > mp.mpf("0.02"):
        return ("D_NEG", mp.mpf(best)) if best < 0 else ("?", None)
    # (b) mean value form of D about the midpoint
    Lm, Im = iv.mpf((l0 + l1) / 2), iv.mpf((i0 + i1) / 2)
    m = payoff(Lm, Im, P)
    dm = spectrum(Lm, Im + P["eta"], P)[2]
    if m[0].a <= 0 or m[3].a <= 0 or dm is None:
        return "?", None
    Em = 2 * P["a_iv"] * iv_sq(Lm) / (1 - iv_sq(Lm)) + iv_sq(m[0] * Im - m[1] * Lm) / (m[0] * m[3])
    pm, _ = eval_p_es_monotone_iv(dm[3], dm[4], P["rhs_iv"], target_exp=8)
    Dm = Lm - Em / (2 * T) - J0 - z * (pm - p0)
    gL, gI = G_grad(L, I, P11, P12, P22, det, P)
    _, p1, p2, _ = eval_p_only_derivs_iv(q1, q2, P["rhs_iv"], target_exp=4)
    kb, ka, kb2 = P["kb"], P["ka"], P["kb2"]
    g = []
    for cr, cd, gG in ((P["c_r1"], P["c_d1"], gL), (P["c_r2"], P["c_d2"], gI)):
        tx = kb * cr + ka * cd
        hx = (t * tx + 2 * kb2 * (cd - 2 * r * cr)) / sq
        g.append(gG - z * (p1 * (hx + tx) / 2 + p2 * (hx - tx) / 2))
    b = (Dm + g[0] * (L - Lm) + g[1] * (I - Im)).b
    return ("D_NEG", mp.mpf(b)) if b < 0 else ("?", None)


def run(P, r0, min_size, limit=None, log=None):
    Llo, Lhi, Ilo, Ihi = P["range"]
    l, I0 = P["l_v_iv"], P["I_v0_iv"]
    B = (lo(l) - r0, hi(l) + r0, lo(I0) - r0, hi(I0) + r0)
    assert Llo < B[0] and B[1] < Lhi and Ilo < B[2] and B[3] < Ihi
    stack = [(Llo, B[0], Ilo, Ihi), (B[1], Lhi, Ilo, Ihi), (B[0], B[1], Ilo, B[2]), (B[0], B[1], B[3], Ihi)]
    cnt = dict(INFEAS_P=0, PROFIT_BELOW_B=0, INFEAS_SIG=0, D_NEG=0, OPEN=0)
    worst, wbox, n = mp.mpf("-inf"), None, 0
    while stack:
        n += 1
        if limit and n > limit:
            cnt["OPEN"] += len(stack)
            break
        l0, l1, i0, i1 = stack.pop()
        c, b = D_upper(l0, l1, i0, i1, P)
        if c != "?":
            cnt[c] += 1
            if b is not None and b > worst:
                worst, wbox = b, [mp.nstr(q, 12) for q in (l0, l1, i0, i1)]
            continue
        if max(l1 - l0, i1 - i0) <= min_size:
            cnt["OPEN"] += 1
            continue
        if l1 - l0 >= i1 - i0:
            m = (l0 + l1) / 2
            stack += [(m, l1, i0, i1), (l0, m, i0, i1)]
        else:
            m = (i0 + i1) / 2
            stack += [(l0, l1, m, i1), (l0, l1, i0, m)]
        if log and n % log == 0:
            print("  evaluated", n, "stack", len(stack), cnt, flush=True)
    return cnt, worst, wbox, n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--H0", default="100")
    ap.add_argument("--point", action="store_true", help="the horizon H0 only, not all H >= H0")
    ap.add_argument("--r0", default="0.001")
    ap.add_argument("--min-size", default="1e-6")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--out", default="outer_g4_window.json")
    a = ap.parse_args()
    t0 = time.time()
    P, S, _ = window_setup(iv.mpf(a.H0), not a.point)
    cnt, worst, wbox, n = run(P, mp.mpf(a.r0), mp.mpf(a.min_size), a.limit, 2000)
    ok = cnt["OPEN"] == 0 and cnt["D_NEG"] > 0 and worst < 0
    res = dict(program="outer_g4_window.py", v="0.20", H="= " + a.H0 if a.point else ">= " + a.H0, r0=a.r0,
               counts=cnt, evaluated=n, max_D_upper=mp.nstr(worst, 12), worst_cell=wbox,
               limited=bool(a.limit), PASS=bool(ok), seconds=round(time.time() - t0, 1))
    print(json.dumps(res, indent=1))
    json.dump(res, open(a.out, "w"), indent=1)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
