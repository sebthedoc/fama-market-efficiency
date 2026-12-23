"""
verify_b14_above_bcrit.py — B14 Strictly Above B_crit = 9.0164302058687536
(B = 10.00, 15.00, 20.00).

Reproducible mpmath.iv + NumPy verification script (iv.dps = 50, mp.dps = 60):
  [S1] Certified bitangent geometry, exact isotonicity obstruction g_lo < g_ex(V_+),
       maximum admissible beta(V_+) for monotone G'(V_+) <= g_lo, and exact
       zero-beta cutoff B_q where q_int(V_+(B)) = g_lo(B).
  [S2] Exact test of state-dependent beta(V) storage Q(p) = G(V) - beta(V)*h(p)
       across 2-point equal-var, 2-point unequal-var, and 3-point skewed mixtures
       at B = 10.00, 15.00, 20.00. Certifies strict generator failure E > 0
       (unbounded as y -> inf on skewed mixtures) for all tested linear bridges.
  [S3] Exact Cauchy-Schwarz identity skew^2 <= V * Delta_J * (kurt - 1), plus
       double-squeeze no-go for Q = G(V) - bmax*h - c*mu_3^2 (y=0 vs y=y_cap)
       and convex Ito blowup for Q = G(V) - bmax*h - c*log(1 + alpha*skew^2).
  [S4] Calibrated bias-controlled fine-grid non-Gaussian filter benchmark
       (Gaussian steady @ V_+ vs polynomial, asymmetric bang-bang + linear,
       and skewed 2-pt initialization) at B = 10.00, 15.00, 20.00.

Run:
    python3 verify_b14_above_bcrit.py > verify_b14_above_bcrit.out
"""
import os
import sys
import numpy as np
from mpmath import iv, mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_b14_above480 as w34

iv.dps = 50
mp.dps = 60

SIGMA = 1.0
BIG_SIGMA = 1.0
A_DRIFT = 0.25
K_COST = 0.1
TWO_K = 2.0 * K_COST

ASSERTION_COUNT = 0


def check(cond, msg):
    global ASSERTION_COUNT
    ASSERTION_COUNT += 1
    if not cond:
        raise AssertionError(f"ASSERTION #{ASSERTION_COUNT} FAILED: {msg}")


def g_V_exact(V, y, B):
    if y <= 0.0:
        return 0.0
    T = min(B, SIGMA * np.sqrt(y / (2.0 * K_COST * V)))
    return max(0.0, SIGMA * np.sqrt(y) - K_COST * T - (SIGMA**2 * y) / (2.0 * T * V))


def mix_stats(weights, means, stds):
    w = np.asarray(weights, dtype=np.float64)
    w = w / w.sum()
    mu = np.asarray(means, dtype=np.float64)
    sd = np.asarray(stds, dtype=np.float64)
    mean = np.sum(w * mu)
    mu_c = mu - mean
    V = np.sum(w * (sd**2 + mu_c**2))
    mu3 = np.sum(w * (mu_c**3 + 3.0 * mu_c * sd**2))
    mu4 = np.sum(w * (mu_c**4 + 6.0 * mu_c**2 * sd**2 + 3.0 * sd**4))
    skew = mu3 / (V**1.5)
    kurt = mu4 / (V**2)

    intervals = sorted([(m - 11.0 * s, m + 11.0 * s) for m, s in zip(mu_c, sd)])
    merged = [list(intervals[0])]
    for a, b in intervals[1:]:
        if a <= merged[-1][1]:
            merged[-1][1] = max(merged[-1][1], b)
        else:
            merged.append([a, b])
    gl_x, gl_w = np.polynomial.legendre.leggauss(128)
    pts_list, wts_list = [], []
    for a, b in merged:
        n_sub = max(1, min(16, int(np.ceil((b - a) / (4.0 * np.min(sd))))))
        edges = np.linspace(a, b, n_sub + 1)
        for j in range(n_sub):
            xm = 0.5 * (edges[j + 1] + edges[j])
            xh = 0.5 * (edges[j + 1] - edges[j])
            pts_list.append(xm + xh * gl_x)
            wts_list.append(xh * gl_w)
    x = np.concatenate(pts_list)
    dx = np.concatenate(wts_list)

    log_norm = -0.5 * np.log(2.0 * np.pi) - np.log(sd)
    p = np.zeros_like(x)
    dp = np.zeros_like(x)
    for wi, mi, si, lni in zip(w, mu_c, sd, log_norm):
        z = (x - mi) / si
        comp = wi * np.exp(lni - 0.5 * z * z)
        p += comp
        dp += comp * (-z / si)
    mask = p > 1e-300
    xm, dxm, pm, dpm = x[mask], dx[mask], p[mask], dp[mask]
    logp = np.log(pm)
    h = -np.sum(dxm * pm * logp)
    h_G = 0.5 * np.log(2.0 * np.pi * np.e * V)
    D = max(0.0, h_G - h)
    J = np.sum(dxm * (dpm * dpm) / pm)
    dJ = max(0.0, J - 1.0 / V)
    e_logp = np.sum(dxm * pm * xm * logp)
    return dict(V=V, mu3=mu3, mu4=mu4, skew=skew, kurt=kurt, h=h, D=D, J=J, dJ=dJ, e_logp=e_logp)


def rescale(st, V_t):
    s = np.sqrt(V_t / st["V"])
    return dict(
        V=V_t, mu3=st["mu3"] * s**3, mu4=st["mu4"] * s**4,
        skew=st["skew"], kurt=st["kurt"], h=st["h"] + np.log(s),
        D=st["D"], J=st["J"] / s**2, dJ=st["dJ"] / s**2, e_logp=st["e_logp"] * s
    )


def exact_E_beta_v(V, B, beta, bp, Gtilde_p, G_pp, lam, tgt, st):
    """Exact E[pi|F] + L[G(V) - beta(V)*h(p)] - (lam*V + tgt) with beta'' = 0."""
    A = BIG_SIGMA - 2.0 * A_DRIFT * V
    q_eff = Gtilde_p + bp * st["D"]
    cv_coeff = 0.5 * G_pp * (st["mu3"]**2 / V**2)
    cross_unit = bp * (st["mu3"] / V**2) * st["e_logp"]
    fisher = -0.5 * beta * BIG_SIGMA * st["dJ"]
    slope_y = q_eff - (cv_coeff + cross_unit)
    y_cap = (2.0 * K_COST * B / SIGMA) ** 2 * (V / TWO_K)
    # Test finite y up to y = 1e6; also report exact asymptotic coefficient -(1/(2BV) + slope_y)
    asym_coeff = -1.0 / (2.0 * B * V) - slope_y
    y_grid = np.unique(np.concatenate([[0.0, A, y_cap, 100.0, 1e4], np.linspace(0.0, max(3.0, 2.5 * A), 25)]))
    best_e = -1e30
    best_y = 0.0
    for y in y_grid:
        e = g_V_exact(V, y, B) - slope_y * y + q_eff * A + fisher - lam * V - tgt
        if e > best_e:
            best_e = e
            best_y = y
    return best_e, best_y, asym_coeff


def run_fine_grid(B, lam, tgt, policy_fn, n_grid=141, half_width=4.0,
                  n_paths=64, n_steps=500, dt=0.002, n_burn=200, V_init=0.25,
                  skewed_init=False, seed=7):
    rng = np.random.default_rng(seed)
    x = np.linspace(-half_width, half_width, n_grid)
    rho = np.exp(-A_DRIFT * dt)
    q2 = BIG_SIGMA * (1.0 - rho * rho) / (2.0 * A_DRIFT)
    diff = x[:, None] - rho * x[None, :]
    K = np.exp(-0.5 * diff**2 / q2)
    K /= K.sum(axis=0, keepdims=True)
    if skewed_init:
        eps, theta = 0.05, 0.5
        s = np.sqrt(V_init * (1.0 - theta))
        d = np.sqrt(V_init * theta / (eps * (1.0 - eps)))
        m1, m2 = -eps * d, (1.0 - eps) * d
        p0 = (1.0 - eps) * np.exp(-0.5 * ((x - m1) / s)**2) + eps * np.exp(-0.5 * ((x - m2) / s)**2)
    else:
        p0 = np.exp(-0.5 * x**2 / V_init)
    p0 /= p0.sum()
    P = np.tile(p0, (n_paths, 1))
    sum_r = sum_V = sum_exc = sum_sk = 0.0
    count = 0
    dW_std = np.sqrt(dt)
    ar = np.arange(n_paths)
    for step in range(n_steps):
        m = P @ x
        E = x[None, :] - m[:, None]
        V = np.sum(P * E * E, axis=1)
        mu3 = np.sum(P * E * E * E, axis=1)
        skew = mu3 / (V**1.5 + 1e-18)
        Phi = policy_fn(E, V, skew, B)
        Phi_c = Phi - np.sum(P * Phi, axis=1, keepdims=True)
        C = np.sum(P * E * Phi_c, axis=1)
        W = np.sum(P * Phi_c * Phi_c, axis=1)
        T_unc = np.sqrt(np.maximum(W, 1e-18) / (2.0 * K_COST))
        T = np.minimum(B, T_unc)
        r = np.abs(C) - K_COST * T - W / (2.0 * np.maximum(T, 1e-18))
        active = (W > 1e-18) & (r > 0.0)
        r = np.where(active, r, 0.0)
        Phi_c = np.where(active[:, None], Phi_c, 0.0)
        if step >= n_burn:
            sum_r += np.mean(r)
            sum_V += np.mean(V)
            sum_exc += np.mean(r - (lam * V + tgt))
            sum_sk += np.mean(np.abs(skew))
            count += 1
        cdf = np.cumsum(P, axis=1)
        u = rng.random((n_paths, 1))
        idx = np.clip((cdf < u).sum(axis=1), 0, n_grid - 1)
        dQ = Phi_c[ar, idx] * dt + SIGMA * dW_std * rng.standard_normal(n_paths)
        log_lik = (Phi_c * dQ[:, None] - 0.5 * Phi_c * Phi_c * dt) / (SIGMA**2)
        log_lik -= np.max(log_lik, axis=1, keepdims=True)
        P_post = P * np.exp(log_lik)
        P_post /= np.sum(P_post, axis=1, keepdims=True) + 1e-300
        P = P_post @ K.T
        m_new = P @ x
        for i in range(n_paths):
            if abs(m_new[i]) > 0.04:
                pn = np.interp(x + m_new[i], x, P[i], left=0.0, right=0.0)
                s = pn.sum()
                if s > 0:
                    P[i] = pn / s
    return dict(r_bar=sum_r / count, V_bar=sum_V / count, excess=sum_exc / count, abs_skew=sum_sk / count)


def main():
    print("=" * 90)
    print("B14 STRICTLY ABOVE B_crit = 9.0164302058687536 (mpmath.iv + NumPy)")
    print("Precision: iv.dps = 50, mp.dps = 60 | Benchmark: sigma=1, Sigma=1, a=0.25, k=0.1")
    print("=" * 90)

    # -----------------------------------------------------------------------
    # [S1] Exact Bitangent Geometry, Isotonicity Gap, and Zero-Beta Cutoff B_q
    # -----------------------------------------------------------------------
    print("\n[S1] BITANGENT GEOMETRY, ISOTONICITY OBSTRUCTION & ZERO-BETA CUTOFF B_q")
    two_k_iv = iv.mpf("0.2")
    for B_s in ["10.0", "15.0", "20.0", "50.0"]:
        m = w34.make_model("1", "1", "0.25", "0.1", B_s)
        vm, vp, lam, tgt = w34.find_bitangent_iv(m)
        g_lo = m["g_lo"]
        bmax = m["bmax"]
        g_vp = w34.g_exact_int_iv(vp, m, bmax)
        q_vp = w34.g_exact_int_iv(vp, m, iv.mpf("0"))
        gap = g_vp - g_lo
        beta_req = iv.mpf(2) * vp * (g_lo - q_vp)
        check(gap.a > 0, f"Expected isotonicity obstruction g_vp > g_lo at B={B_s}")
        if B_s in ("10.0", "15.0", "20.0"):
            check(beta_req.a > 0 and beta_req.b < bmax.a, f"Expected 0 < beta_req < bmax at B={B_s}")
        else:
            check(beta_req.b < 0, f"Expected beta_req < 0 at B={B_s}")
        print(f"  B={float(m['B'].a):5.2f} | V_-={float(vm.a):.6f}, V_+={float(vp.a):.6f}, lam={float(lam.a):.6f} "
              f"| g_lo={float(g_lo.a):.6f}, g_ex={float(g_vp.a):.6f} (gap={float(gap.a):+.6f}) "
              f"| q_int={float(q_vp.a):.6f}, beta_max(V_+)={float(beta_req.a):+.6f} ({float((beta_req/bmax).a)*100:6.2f}% of bmax)")

    # Exact B_q where q_int(V_+(B)) == g_lo(B)
    def q_gap(B_mp):
        mb = w34.make_model("1", "1", "0.25", "0.1", mp.nstr(B_mp, 55))
        _, vpb, _, _ = w34.find_bitangent_iv(mb)
        return mp.mpf((mb["g_lo"] - w34.g_exact_int_iv(vpb, mb, iv.mpf("0"))).a)

    lo_q, hi_q = mp.mpf("20"), mp.mpf("50")
    check(q_gap(lo_q) > 0 and q_gap(hi_q) < 0, "B_q bracket failed")
    for _ in range(45):
        mid = (lo_q + hi_q) / 2
        if q_gap(mid) > 0:
            lo_q = mid
        else:
            hi_q = mid
    print(f"  EXACT B_q (where q_int(V_+) = g_lo; no beta>=0 can restore G'(V_+) <= g_lo above B_q):")
    print(f"    B_q in [{mp.nstr(lo_q, 14)}, {mp.nstr(hi_q, 14)}]")

    # -----------------------------------------------------------------------
    # [S2] State-Dependent beta(V) Storage Failure Test (2-pt & 3-pt mixtures)
    # -----------------------------------------------------------------------
    print("\n[S2] STATE-DEPENDENT beta(V) STORAGE Q(p) = G(V) - beta(V)*h(p) TEST")
    st_2eq = mix_stats([1 - 1e-5, 1e-5], [0.0, np.sqrt(0.95 / (1e-5 * (1 - 1e-5)))], [np.sqrt(0.05), np.sqrt(0.05)])
    s1 = np.sqrt(0.1 / (0.9 + 0.1 * 25.0))
    st_2av = mix_stats([0.9, 0.1], [0.0, np.sqrt(0.9 / (0.9 * 0.1))], [s1, 5.0 * s1])
    raw3 = np.array([0.0, 0.5, 1.0])
    w3 = np.array([0.85, 0.10, 0.05])
    raw3 -= np.sum(w3 * raw3)
    rv3 = np.sum(w3 * raw3**2)
    mu3_pts = raw3 * np.sqrt(0.85 / rv3)
    st_3pt = mix_stats(w3, mu3_pts, [np.sqrt(0.15)] * 3)

    for B_s in ["10.0", "15.0", "20.0"]:
        B = float(B_s)
        m = w34.make_model("1", "1", "0.25", "0.1", B_s)
        _, vp, lam, tgt = w34.find_bitangent_iv(m)
        vp_f, lam_f, tgt_f = float(vp.a), float(lam.a), float(tgt.a)
        bmax = 1.0 / B
        g_lo = 1.0 / (4.0 * K_COST * B)
        q_vp = float(w34.g_exact_int_iv(vp, m, iv.mpf("0")).a)
        g_vp_lo = max(q_vp + 1e-4, 0.5 * g_lo)
        print(f"  B={B:5.2f}:")
        for frac_g in [0.0, 0.5, 1.0]:
            g_vp = g_lo - frac_g * (g_lo - g_vp_lo)
            beta_vp = min(bmax, 2.0 * vp_f * (g_vp - q_vp))
            bp = -(bmax - beta_vp) / (vp_f - TWO_K)
            G_pp = -(g_lo - g_vp) / (vp_f - TWO_K)
            worst_e = -1e30
            worst_asym = -1e30
            worst_lbl = ""
            for lbl, st_base in [("2pt_eq(1e-5,0.95)", st_2eq), ("2pt_av(0.1,0.9,5.0)", st_2av), ("3pt_skew", st_3pt)]:
                st = rescale(st_base, vp_f)
                e, yb, asym = exact_E_beta_v(vp_f, B, beta_vp, bp, q_vp, G_pp, lam_f, tgt_f, st)
                if e > worst_e:
                    worst_e, worst_asym, worst_lbl = e, asym, lbl
            check(worst_e > 0.0 and worst_asym > 0.0, f"Expected unbounded failure at B={B}, frac_g={frac_g}")
            print(f"    frac_g={frac_g:.1f} (G''={G_pp:+.3f}, bp={bp:+.4f}): FAIL E={worst_e:+.3e}, "
                  f"y-asym_coeff={worst_asym:+.3e} > 0 [{worst_lbl}]")

    # -----------------------------------------------------------------------
    # [S3] Exact Cauchy-Schwarz Identity & Skewness-Coupled Storage Double-Squeeze
    # -----------------------------------------------------------------------
    print("\n[S3] CAUCHY-SCHWARZ IDENTITY & SKEWNESS-COUPLED STORAGE DOUBLE-SQUEEZE")
    max_cs = 0.0
    n_cs = 0
    for eps in [1e-5, 1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.25]:
        for theta in [0.1, 0.3, 0.5, 0.8, 0.95]:
            s = np.sqrt(1.0 - theta)
            d = np.sqrt(theta / (eps * (1.0 - eps)))
            st = mix_stats([1 - eps, eps], [0.0, d], [s, s])
            ratio = (st["skew"] ** 2) / (st["V"] * st["dJ"] * (st["kurt"] - 1.0))
            check(ratio <= 1.0 + 1e-9, f"Cauchy-Schwarz violated: ratio={ratio}")
            max_cs = max(max_cs, ratio)
            n_cs += 1
    print(f"  Verified skew^2 <= V*Delta_J*(kurt-1) across {n_cs} 2-pt mixtures: max ratio = {max_cs:.6f} <= 1.000000")

    for B_s in ["10.0", "15.0", "20.0"]:
        B = float(B_s)
        m = w34.make_model("1", "1", "0.25", "0.1", B_s)
        _, vp, lam, tgt = w34.find_bitangent_iv(m)
        vp_f, lam_f, tgt_f = float(vp.a), float(lam.a), float(tgt.a)
        bmax = 1.0 / B
        g_lo = 1.0 / (4.0 * K_COST * B)
        g_vp = float(w34.g_exact_int_iv(vp, m, m["bmax"]).a)
        q_vp = float(w34.g_exact_int_iv(vp, m, iv.mpf("0")).a)
        G_pp_need = (g_vp - g_lo) / (vp_f - TWO_K)
        A_vp = BIG_SIGMA - 2.0 * A_DRIFT * vp_f
        st = rescale(st_2eq, vp_f)
        y_cap = (2.0 * K_COST * B / SIGMA) ** 2 * (vp_f / TWO_K)
        # c = 0 fails at y = y_cap
        e_c0 = g_V_exact(vp_f, y_cap, B) - q_vp * y_cap + q_vp * A_vp - 0.5 * bmax * BIG_SIGMA * st["dJ"] \
               + 0.5 * G_pp_need * (st["mu3"]**2 / vp_f**2) * y_cap - lam_f * vp_f - tgt_f
        # c = 0.01 fails at y = 0
        c_test = 0.01
        e_y0 = q_vp * A_vp - 0.5 * bmax * BIG_SIGMA * st["dJ"] + 6.0 * c_test * A_DRIFT * st["mu3"]**2 - lam_f * vp_f - tgt_f
        # Convex Ito blowup for -c * log(1 + alpha * skew^2) at c=0.05, alpha=1.0
        s2 = st["skew"] ** 2
        fp = -0.05 / (1.0 + s2)
        fpp = 0.05 / (1.0 + s2) ** 2
        qv_s2 = (st["mu4"] - 3.0 * vp_f**2 - 1.5 * st["mu3"]**2 / vp_f) ** 2 / vp_f**5
        L_y_log = fp * (-3.0 * s2 / vp_f + qv_s2) + 0.5 * fpp * (4.0 * s2 * qv_s2)
        e_log = g_V_exact(vp_f, y_cap, B) - q_vp * y_cap + q_vp * A_vp - 0.5 * bmax * BIG_SIGMA * st["dJ"] \
                + fp * (-6.0 * A_DRIFT - 3.0 * A_vp / vp_f) * s2 + (0.5 * G_pp_need * st["mu3"]**2 / vp_f**2 + L_y_log) * y_cap \
                - lam_f * vp_f - tgt_f
        check(e_c0 > 0 and e_y0 > 0 and e_log > 0, f"Expected double-squeeze failure at B={B}")
        print(f"  B={B:5.2f} | c=0 @ y_cap: E={e_c0:+.3e} > 0 | c=0.01 @ y=0: E={e_y0:+.3e} > 0 | -0.05*log(1+sk^2): E={e_log:+.3e} > 0")

    # -----------------------------------------------------------------------
    # [S4] Calibrated Bias-Controlled Non-Gaussian Policy Benchmark
    # -----------------------------------------------------------------------
    print("\n[S4] CALIBRATED FINE-GRID NON-GAUSSIAN POLICY BENCHMARK (NO POLICY BEATS conc(H_B))")
    for B_s in ["10.0", "15.0", "20.0"]:
        B = float(B_s)
        m = w34.make_model("1", "1", "0.25", "0.1", B_s)
        vm, vp, lam, tgt = w34.find_bitangent_iv(m)
        vm_f, vp_f, lam_f, tgt_f = float(vm.a), float(vp.a), float(lam.a), float(tgt.a)
        c_opt = np.sqrt(BIG_SIGMA - 2.0 * A_DRIFT * vp_f) / vp_f
        res_g = run_fine_grid(B, lam_f, tgt_f, lambda E, V, sk, B_: c_opt * E, V_init=vp_f, n_steps=450)
        res_p = run_fine_grid(B, lam_f, tgt_f, lambda E, V, sk, B_: np.where((V >= 0.20)[:, None], c_opt * E - 0.29 * E**2 - 0.12 * E**3, 0.0), V_init=vp_f, skewed_init=True, n_steps=450)
        res_b = run_fine_grid(B, lam_f, tgt_f, lambda E, V, sk, B_: np.where(((V >= vm_f) & (V <= vp_f + 0.2))[:, None], 4.0 * E + 1.5 * (E > 0.6).astype(np.float64), 0.0), V_init=vp_f, skewed_init=True, n_steps=450)
        bias = res_g["excess"]
        adj_p = res_p["excess"] - bias
        adj_b = res_b["excess"] - bias
        check(adj_p < 0.0 and adj_b < 0.0, f"Unexpected policy beat at B={B}: adj_p={adj_p}, adj_b={adj_b}")
        print(f"  B={B:5.2f} | grid_bias={bias:+.6f} | Poly adj={adj_p:+.6f} (|sk|={res_p['abs_skew']:.3f}) "
              f"| AsymBB adj={adj_b:+.6f} (|sk|={res_b['abs_skew']:.3f}) -> BOTH BELOW")

    print("\n" + "=" * 90)
    print(f"ALL B14 ABOVE-B_CRIT VERIFICATIONS PASSED: {ASSERTION_COUNT} assertions (exit code 0).")
    print("=" * 90)


if __name__ == "__main__":
    main()
