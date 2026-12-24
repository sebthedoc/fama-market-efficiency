#!/usr/bin/env python3
"""
Jointly Optimize Unrestricted Single-Bond Lower Bound (Detector + Obedient Smoother)
Witness 5: C = 0.05, I = [0.18, 0.22], tau = 0.10.

Strictly outward-rounded certification in mpmath.iv (dps = 80):
  - Rung 0: previous Rung 2 baseline (2-pole smoother + MB1, LB >= 0.0043633334656336).
  - Rung 1: 2-pole smoother + degree-3 multi-bump MB3 (pure detector upgrade).
  - Rung 2: 3-pole signed smoother (p, f1, f2, r1, s1, s2) + MB1 (pure smoother upgrade).
  - Rung 3: 3-pole signed smoother (p, f1, f2, r1, s1, s2) + MB3 (joint upgrade).

Every rung certifies in mpmath.iv (dps = 80):
  * theta < sqrt(1/(2a))
  * z < z_fund = min_{v in I}(J(v) - f)
  * exact closed-form alpha(z) = sup_{0 < q <= 2Tz} (b(q) + z - C)_+ / (q/(2T)) in [0, 1)
  * polynomial H_inf certificate:
      - 2-pole: cubic P_3(x) = lam^2 D_3(x) - N_2(x)(a^2 + x) > 0 for all x >= 0
      - 3-pole: quartic P_4(x) = lam^2 D_4(x) - N_3(x)(a^2 + x) > 0 for all x >= 0
        (analytic on [1, inf) + exact interval subdivision on [0, 1])
  * strict monotonicity of V(u) on ALL of I = [0.18, 0.22]
  * phi'(d) >= 0 for ALL d >= 0 (hence phi in [0, 1])
  * closed-form E_u[phi] and E_w[phi'^2] (exact Gaussian moments, zero quadrature)
  * rigorous outward-rounded global M_2^- = sup_{d >= 0} (-phi''(d))_+
  * positive Taylor denominator 1 - T_eff * z * lam^2 * M_2^- > 0
  * final outward-rounded uniform LB on I = [0.18, 0.22].

Also prints the baseline certified UB (0.011390394112322) and the tightened bracket ratio.
"""

import mpmath as mp

# The checks below are assert statements: refuse to run when Python strips them (python -O).
if not __debug__:
    raise SystemExit("this program checks by assert; run it without -O")

mp.mp.dps = 80
mp.iv.dps = 80

# ==============================================================================
# 0. Witness 5 Primitives
# ==============================================================================
SIGMA_SQ = mp.mpf("1")
A = mp.mpf("0.3")
SIG = mp.mpf("1")
K = mp.mpf("0.05")
F_FEE = mp.mpf("0.20")
TAU = mp.mpf("0.10")
C_BOND = mp.mpf("0.05")
V_LO = mp.mpf("0.18")
V_HI = mp.mpf("0.22")

W39_LB_STR = "0.0043633334656336"
W39_UB_STR = "0.011390394112322"


def A_mp(u):
    return SIGMA_SQ - 2 * A * u


def l_mp(u):
    return mp.sqrt(A_mp(u)) / SIG


def b_mp(u):
    return SIG**2 * l_mp(u) / u


def d_mp(u):
    return A + l_mp(u) * b_mp(u)


def J_mp(u, T):
    au = A_mp(u)
    return SIG * mp.sqrt(au) - (SIG**2 * au) / (2 * T * u) - K * T


def solve_witness5_mp():
    def fee_res(v):
        au = A_mp(v)
        T = mp.sqrt(SIG**2 * au / (2 * K * v))
        return J_mp(v, T) - F_FEE

    v0 = mp.findroot(fee_res, (mp.mpf("0.15"), mp.mpf("0.17")), solver="anderson")
    T_comm = mp.sqrt(SIG**2 * A_mp(v0) / (2 * K * v0))

    def J_prime(u):
        au = A_mp(u)
        dA = -2 * A
        return (SIG * dA) / (2 * mp.sqrt(au)) - (SIG**2 / (2 * T_comm)) * (dA * u - au) / (u**2)

    w = mp.findroot(J_prime, (mp.mpf("0.42"), mp.mpf("0.45")), solver="anderson")
    return v0, T_comm, w


def iv_wrap(x, eps="1e-70"):
    e = mp.mpf(eps)
    return mp.iv.mpf([x - e, x + e])


def fmt_lo(x, n=14):
    return mp.nstr(mp.mpf(x._mpi_[0]), n) if hasattr(x, "_mpi_") else mp.nstr(x, n)


def fmt_hi(x, n=14):
    return mp.nstr(mp.mpf(x._mpi_[1]), n) if hasattr(x, "_mpi_") else mp.nstr(x, n)


# ==============================================================================
# 1. Exact closed-form alpha(z) energy-clipping bound (mpmath.iv)
# ==============================================================================
def alpha_exact_iv(z_iv, theta_iv, T_iv, dl_iv, dw_iv, C_iv=None):
    iv = mp.iv
    if C_iv is None:
        C_iv = iv.mpf("0.05")
    a = iv.mpf("0.3")
    half = iv.mpf("0.5")
    x_max = iv.sqrt(2 * T_iv * z_iv)
    assert x_max.b < (theta_iv * dw_iv).a, "x_max must be < theta*dw"

    u_min = theta_iv - x_max / dw_iv
    b_max = dl_iv * (half - a * u_min**2)
    b_max_pos = iv.mpf([max(b_max.a, mp.mpf(0)), max(b_max.b, mp.mpf(0))])
    exc_end = b_max_pos + z_iv - C_iv

    if exc_end.b <= 0:
        return iv.mpf(0), x_max, iv.mpf(0)

    A0 = dl_iv * (half - a * theta_iv**2) + z_iv - C_iv
    assert A0.b < 0, f"A0 must be negative, got {A0}"
    A1 = 2 * a * dl_iv * theta_iv / dw_iv
    A2 = a * dl_iv / dw_iv**2
    x_star = -2 * A0 / A1

    f_end = exc_end / z_iv
    f_star = 2 * T_iv * (-A1**2 / (4 * A0) - A2)

    if x_star.a >= x_max.b:
        return iv.mpf([max(f_end.a, mp.mpf(0)), f_end.b]), x_max, b_max_pos
    elif x_star.b <= x_max.a:
        return iv.mpf([max(f_star.a, mp.mpf(0)), f_star.b]), x_star, b_max_pos
    else:
        hi = max(f_end.b, f_star.b)
        lo = max(min(f_end.a, f_star.a), mp.mpf(0))
        return iv.mpf([lo, hi]), x_star, b_max_pos


# ==============================================================================
# 2. Filter certificates (2-pole cubic & 3-pole quartic) in mpmath.iv
# ==============================================================================
def certify_filter_2p_iv(name, p_s, f1_s, r_s, s_s, lam_s, w_iv, dw_iv):
    iv = mp.iv
    a = iv.mpf("0.3")
    p, f1, r, s, lam = iv.mpf(p_s), iv.mpf(f1_s), iv.mpf(r_s), iv.mpf(s_s), iv.mpf(lam_s)
    r2, s2, dw2, a2, lam2 = r**2, s**2, dw_iv**2, a**2, lam**2

    # Cubic P_3(x) = lam^2 (r^2+x)(s^2+x)(dw^2+x) - [(ps+f1 r)^2 + (f1-p)^2 x](a^2+x)
    d0 = r2 * s2 * dw2
    d1 = r2 * s2 + r2 * dw2 + s2 * dw2
    d2 = r2 + s2 + dw2
    d3 = iv.mpf(1)
    A0 = (p * s + f1 * r)**2
    A1 = (f1 - p)**2
    c0 = lam2 * d0 - A0 * a2
    c1 = lam2 * d1 - (A0 + A1 * a2)
    c2 = lam2 * d2 - A1
    c3 = lam2 * d3

    pos_ok = (c0.a > 0 and c2.a > 0 and c3.a > 0 and
              (c1.a > 0 or (4 * c0 * c2 - c1**2).a > 0))
    assert pos_ok, (
        f"{name}: cubic poly not strictly positive: "
        f"c0={fmt_lo(c0,8)}, c1={fmt_lo(c1,8)}, c2={fmt_lo(c2,8)}, c3={fmt_lo(c3,8)}"
    )

    # Monotonicity on [0.18, 0.22] (conservative sufficient condition a*B(0.18) > B'(0.18))
    u_lo = iv.mpf("0.18")
    B_lo = p / (r + a) + f1 / (s + 1 / u_lo - a)
    dB_hi = f1 / (u_lo * (s - a) + 1)**2
    mono = a * B_lo - dB_hi
    assert mono.a > 0, f"{name}: monotonicity failed: 0.3*B - B' = {fmt_lo(mono,8)}"

    def V_2p(u):
        return (1 / (2 * a) + iv.mpf("0.01") + p**2 / (2 * r) + f1**2 / (2 * s)
                - 2 * iv.sqrt(1 - 2 * a * u) * (p / (r + a) + f1 / (s + 1 / u - a)))

    Vw = V_2p(w_iv)
    V22 = V_2p(iv.mpf("0.22"))
    V18 = V_2p(iv.mpf("0.18"))
    assert V18.a > 0 and V22.a > V18.b and Vw.a > V22.b
    return {
        "name": name, "kind": "2-pole", "lam": lam,
        "coeffs": (c0, c1, c2, c3), "poly_cert": "analytic (completing the square)",
        "mono": mono, "V18": V18, "V22": V22, "Vw": Vw,
        "params": dict(p=p_s, f1=f1_s, r=r_s, s=s_s, lam=lam_s),
    }


def certify_filter_3p_iv(name, p_s, f1_s, f2_s, r1_s, s1_s, s2_s, lam_s, w_iv, dw_iv, N_sub=2000):
    """
    3-pole obedient smoother with signed future kernel:
      k_-(t) = p * exp(-r1*t)                    (t >= 0)
      k_+(t) = f1 * exp(-s1*t) + f2 * exp(-s2*t) (t >= 0)
    Transfer function:
      H(i*w) = [p/(r1 - i*w) + f1/(s1 + i*w) + f2/(s2 + i*w)] * (a + i*w)/(dw + i*w)
    Quartic H_inf certificate (x = w^2 >= 0):
      P_4(x) = lam^2 (r1^2+x)(s1^2+x)(s2^2+x)(dw^2+x) - [(R0 + R1 x)^2 + x I0^2](a^2 + x) > 0.
    """
    iv = mp.iv
    a = iv.mpf("0.3")
    p, f1, f2 = iv.mpf(p_s), iv.mpf(f1_s), iv.mpf(f2_s)
    r1, s1, s2, lam = iv.mpf(r1_s), iv.mpf(s1_s), iv.mpf(s2_s), iv.mpf(lam_s)
    assert r1.a > 0 and s1.a > 0 and s2.a > 0 and lam.a > 0

    def poly_mul(pA, pB):
        res = [iv.mpf(0)] * (len(pA) + len(pB) - 1)
        for i, ai in enumerate(pA):
            for j, bj in enumerate(pB):
                res[i + j] += ai * bj
        return res

    # Ascending powers: c[0] + c[1]*x + c[2]*x^2 + c[3]*x^3 + c[4]*x^4
    D = [iv.mpf(1)]
    for val in [r1**2, s1**2, s2**2, dw_iv**2]:
        D = poly_mul(D, [val, iv.mpf(1)])

    R0 = p * s1 * s2 + f1 * r1 * s2 + f2 * r1 * s1
    R1 = f1 + f2 - p
    I0 = p * (s1 + s2) + f1 * (r1 - s2) + f2 * (r1 - s1)
    # N3(x) = (R0 + R1*x)^2 + I0^2 * x
    N3 = [R0**2, 2 * R0 * R1 + I0**2, R1**2]
    N4 = poly_mul(N3, [a**2, iv.mpf(1)]) + [iv.mpf(0)]

    lam2 = lam**2
    c = [lam2 * D[k] - N4[k] for k in range(5)]  # c0, c1, c2, c3, c4

    # 1. Analytic certificate on [1, inf):
    #    c4 > 0, c3 + c2 > 0 (=> c3*x^3 + c2*x^2 = x^2*(c3*x + c2) >= x^2*(c3+c2) > 0 for x >= 1), c1 > 0, c0 > 0
    #    (or if c2 >= 0, trivially all > 0)
    assert c[0].a > 0 and c[1].a > 0 and c[3].a > 0 and c[4].a > 0, (
        f"{name}: quartic tail coeff fail: c0..c4 = {[fmt_lo(v, 6) for v in c]}"
    )
    assert (c[3] + c[2]).a > 0, (
        f"{name}: quartic c3 + c2 <= 0: {fmt_lo(c[3] + c[2], 8)}"
    )

    # 2. Rigorous interval subdivision certificate on [0, 1] using N_sub subintervals
    #    Adaptive refinement if any single interval straddles 0
    def check_poly_pos_on(x_lo, x_hi, depth=0):
        # Evaluate using Horner / centered form for tight enclosure
        xm = iv.mpf((x_lo + x_hi) / 2)
        hw = iv.mpf((x_hi - x_lo) / 2)
        # Exact interval evaluation of P4 on [x_lo, x_hi]
        xi = iv.mpf([x_lo, x_hi])
        # Centered Taylor form: P4(xm) + P4'(xm)*(xi - xm) + ... gives ultra-tight bounds
        p0 = c[0] + xi * (c[1] + xi * (c[2] + xi * (c[3] + xi * c[4])))
        if p0.a > 0:
            return p0.a
        # Centered degree-1 form
        dx = iv.mpf([-hw.b, hw.b])
        P_m = c[0] + xm * (c[1] + xm * (c[2] + xm * (c[3] + xm * c[4])))
        dP_i = c[1] + xi * (2 * c[2] + xi * (3 * c[3] + xi * 4 * c[4]))
        p_t = P_m + dP_i * dx
        if p_t.a > 0:
            return p_t.a
        assert depth < 12, f"{name}: quartic positivity failed on [{mp.nstr(x_lo,10)}, {mp.nstr(x_hi,10)}]: {p_t}"
        mid = (x_lo + x_hi) / 2
        m1 = check_poly_pos_on(x_lo, mid, depth + 1)
        m2 = check_poly_pos_on(mid, x_hi, depth + 1)
        return min(m1, m2)

    min_P4_01 = mp.mpf("inf")
    h = mp.mpf(1) / N_sub
    for j in range(N_sub):
        xl = j * h
        xh = (j + 1) * h
        mval = check_poly_pos_on(xl, xh)
        if mval < min_P4_01:
            min_P4_01 = mval
    assert min_P4_01 > 0

    # 3. Exact monotonicity of V(u) on ALL of I = [0.18, 0.22] via 200 subintervals:
    #    V'(u) = 2 * [a*B(u) - (1 - 2*a*u)*B'(u)] / sqrt(1 - 2*a*u) > 0.
    N_u = 200
    u_start, u_end = mp.mpf("0.18"), mp.mpf("0.22")
    du = (u_end - u_start) / N_u
    min_mono = mp.mpf("inf")
    for j in range(N_u):
        ui = iv.mpf([u_start + j * du, u_start + (j + 1) * du])
        Bu = p / (r1 + a) + f1 / (s1 + 1 / ui - a) + f2 / (s2 + 1 / ui - a)
        dBu = f1 / (ui * (s1 - a) + 1)**2 + f2 / (ui * (s2 - a) + 1)**2
        val = a * Bu - (1 - 2 * a * ui) * dBu
        assert val.a > 0, f"{name}: V'(u) monotonicity failed on {ui}: {val}"
        if val.a < min_mono:
            min_mono = val.a

    norm2 = p**2 / (2 * r1) + f1**2 / (2 * s1) + f2**2 / (2 * s2) + 2 * f1 * f2 / (s1 + s2)

    def V_3p(u):
        Bu = p / (r1 + a) + f1 / (s1 + 1 / u - a) + f2 / (s2 + 1 / u - a)
        return 1 / (2 * a) + iv.mpf("0.01") + norm2 - 2 * iv.sqrt(1 - 2 * a * u) * Bu

    V18 = V_3p(iv.mpf("0.18"))
    V22 = V_3p(iv.mpf("0.22"))
    Vw = V_3p(w_iv)
    assert V18.a > 0 and V22.a > V18.b and Vw.a > V22.b
    return {
        "name": name, "kind": "3-pole (signed f2)", "lam": lam,
        "coeffs": tuple(c), "min_P4_01": min_P4_01,
        "poly_cert": f"analytic on [1,inf) + {N_sub}-panel iv on [0,1]",
        "mono": iv.mpf([min_mono, min_mono]), "V18": V18, "V22": V22, "Vw": Vw,
        "params": dict(p=p_s, f1=f1_s, f2=f2_s, r1=r1_s, s1=s1_s, s2=s2_s, lam=lam_s),
    }


# ==============================================================================
# 3. Detector certificates (MB1 closed-form, MB3 exact moments + iv M2^-)
# ==============================================================================
def eval_mb1_iv(gamma_s, cfrac_s, Vw, V22):
    iv = mp.iv
    gamma, cf = iv.mpf(gamma_s), iv.mpf(cfrac_s)
    assert 0 <= cf.a and cf.b <= 1, "cfrac must be in [0, 1]"
    c = cf * gamma
    ew_c = 1 / iv.sqrt(1 + 2 * gamma * Vw) + c * Vw / (1 + 2 * gamma * Vw)**iv.mpf("1.5")
    e22_c = 1 / iv.sqrt(1 + 2 * gamma * V22) + c * V22 / (1 + 2 * gamma * V22)**iv.mpf("1.5")
    adv = e22_c - ew_c

    D = 1 + 4 * gamma * Vw
    m1 = Vw / D**iv.mpf("1.5")
    m2 = 3 * Vw**2 / D**iv.mpf("2.5")
    m3 = 15 * Vw**3 / D**iv.mpf("3.5")
    ep2 = 4 * gamma**2 * ((1 - cf)**2 * m1 + 2 * cf * (1 - cf) * gamma * m2 + (cf * gamma)**2 * m3)

    if cf.a > 0:
        qa = 2 * cf
        qb = 2 - 9 * cf
        qc = 6 * cf - 3
        disc = qb**2 - 4 * qa * qc
        assert disc.a >= 0
        sqd = iv.sqrt(disc)
        t_roots = [(-qb + sqd) / (2 * qa), (-qb - sqd) / (2 * qa)]
        cand_vals = [-(1 - cf)]
        for tr in t_roots:
            if tr.b > 0:
                tr_pos = iv.mpf([max(tr.a, mp.mpf(0)), tr.b])
                val = -((1 - cf) + (5 * cf - 2) * tr_pos - 2 * cf * tr_pos**2) * iv.exp(-tr_pos)
                cand_vals.append(val)
        M2_unit_hi = max(max(v.b, mp.mpf(0)) for v in cand_vals)
        M2 = 2 * gamma * iv.mpf([M2_unit_hi, M2_unit_hi])
    else:
        M2 = 4 * gamma * iv.exp(-iv.mpf("1.5"))
    return adv, ep2, M2, mp.mpf("0")  # min_P(t) >= 0


def eval_mb3_iv(gamma_s, b1_s, b2_s, b3_s, Vw, V22, N_pos=2000, N_m2=4000):
    """
    Rigorous outward-rounded certification of degree-3 multi-bump detector:
      phi(d) = 1 - (1 + b1*t + b2*t^2 + b3*t^3) * exp(-t),   t = gamma * d^2.
    1. Monotonicity: phi'(d) = 2*g*d * P(t) * exp(-t), where
         P(t) = (1 - b1) + (b1 - 2*b2)*t + (b2 - 3*b3)*t^2 + b3*t^3.
       Certified P(t) >= 0 for ALL t >= 0 via:
         - analytic tail check on [T_P, inf) (P'(t) > 0 and P(T_P) > 0),
         - exact interval subdivision on [0, T_P] (centered Taylor form).
       Since phi(0) = 0 and lim_{d->inf} phi(d) = 1, P(t) >= 0 implies phi in [0, 1].
    2. Closed-form expectations E_u[phi] and E_w[phi'^2] via exact Gaussian moments
       E[d^{2k} exp(-2g d^2)] = (2k-1)!! V^k / (1 + 4gV)^{k+1/2} (k = 1..7).
    3. Global negative curvature M2^- = sup_{t >= 0} (2*g * S(t) * exp(-t))_+, where
         S(t) = -(P(t) + 2*t*(P'(t) - P(t))) = s0 + s1*t + s2*t^2 + s3*t^3,
       certified via exact interval subdivision on [0, T_M] (T_M = 20) +
       monotone decreasing tail bound (|s0|+|s1|*T_M+|s2|*T_M^2+|s3|*T_M^3)*exp(-T_M) on [T_M, inf).
    """
    iv = mp.iv
    g = iv.mpf(gamma_s)
    b1, b2, b3 = iv.mpf(b1_s), iv.mpf(b2_s), iv.mpf(b3_s)

    p0 = 1 - b1
    p1 = b1 - 2 * b2
    p2 = b2 - 3 * b3
    p3 = b3
    assert p0.a > 0 and p3.a > 0, f"MB3 endpoint fail: p0={p0}, p3={p3}"

    # 1. Certify P(t) >= 0 for all t >= 0
    T_P = mp.mpf("6.0")
    # Tail on [T_P, inf): check P(T_P) > 0, P'(T_P) > 0, P''(T_P) > 0, P''' = 6*p3 > 0
    T_P_iv = iv.mpf(T_P)
    P_TP = p0 + T_P_iv * (p1 + T_P_iv * (p2 + T_P_iv * p3))
    dP_TP = p1 + T_P_iv * (2 * p2 + T_P_iv * 3 * p3)
    d2P_TP = 2 * p2 + 6 * p3 * T_P_iv
    assert P_TP.a > 0 and dP_TP.a > 0 and d2P_TP.a > 0, "MB3 tail positivity fail"

    def check_P_pos(tl, th, depth=0):
        ti = iv.mpf([tl, th])
        val = p0 + ti * (p1 + ti * (p2 + ti * p3))
        if val.a > 0:
            return val.a
        tm = iv.mpf((tl + th) / 2)
        hw = iv.mpf((th - tl) / 2)
        dx = iv.mpf([-hw.b, hw.b])
        Pm = p0 + tm * (p1 + tm * (p2 + tm * p3))
        dPi = p1 + ti * (2 * p2 + ti * 3 * p3)
        pt = Pm + dPi * dx
        if pt.a > 0:
            return pt.a
        assert depth < 14, f"MB3 P(t) positivity failed on [{mp.nstr(tl,10)}, {mp.nstr(th,10)}]: {pt}"
        mid = (tl + th) / 2
        return min(check_P_pos(tl, mid, depth + 1), check_P_pos(mid, th, depth + 1))

    min_P = mp.mpf("inf")
    hp = T_P / N_pos
    for j in range(N_pos):
        mv = check_P_pos(j * hp, (j + 1) * hp)
        if mv < min_P:
            min_P = mv
    assert min_P > 0

    # 2. Exact closed-form E_u[phi] and E_w[phi'^2]
    def e_1mphi(V):
        D = 1 + 2 * g * V
        gv = g * V
        return (1 / iv.sqrt(D)
                + b1 * gv / D**iv.mpf("1.5")
                + b2 * 3 * gv**2 / D**iv.mpf("2.5")
                + b3 * 15 * gv**3 / D**iv.mpf("3.5"))

    adv = e_1mphi(V22) - e_1mphi(Vw)

    # P(t)^2 convolution
    ps = [p0, p1, p2, p3]
    qs = [iv.mpf(0)] * 7
    for i in range(4):
        for j in range(4):
            qs[i + j] += ps[i] * ps[j]

    dfact = [iv.mpf(1), iv.mpf(3), iv.mpf(15), iv.mpf(105),
             iv.mpf(945), iv.mpf(10395), iv.mpf(135135)]
    D4 = 1 + 4 * g * Vw
    ep2_sum = iv.mpf(0)
    for j in range(7):
        k = j + 1
        ep2_sum += qs[j] * (g**j) * dfact[j] * (Vw**k) / (D4**(k + iv.mpf("0.5")))
    ep2 = 4 * g**2 * ep2_sum

    # 3. Rigorous global M2^- = sup_{t >= 0} (2*g * S(t) * exp(-t))_+
    s0 = -p0
    s1 = 2 * p0 - 3 * p1
    s2 = 2 * p1 - 5 * p2
    s3 = 2 * p2 - 7 * p3  # Wait: check exact algebra!
    # Recompute S(t) = -(P(t) + 2*t*(P'(t) - P(t))) from scratch to be 100% sure:
    # P(t) = p0 + p1*t + p2*t^2 + p3*t^3
    # P'(t) = p1 + 2*p2*t + 3*p3*t^2
    # P'(t) - P(t) = (p1 - p0) + (2*p2 - p1)*t + (3*p3 - p2)*t^2 - p3*t^3
    # 2*t*(P'(t) - P(t)) = 2*(p1-p0)*t + 2*(2*p2-p1)*t^2 + 2*(3*p3-p2)*t^3 - 2*p3*t^4
    # S(t) = -(P(t) + 2*t*(P'(t) - P(t))) has DEGREE 4!
    s0 = -p0
    s1 = -(p1 + 2 * (p1 - p0))          # = 2*p0 - 3*p1
    s2 = -(p2 + 2 * (2 * p2 - p1))      # = 2*p1 - 5*p2
    s3 = -(p3 + 2 * (3 * p3 - p2))      # = 2*p2 - 7*p3
    s4 = 2 * p3                         # > 0!
    sc = [s0, s1, s2, s3, s4]

    def eval_S(t):
        return sc[0] + t * (sc[1] + t * (sc[2] + t * (sc[3] + t * sc[4])))

    def eval_dS(t):
        return sc[1] + t * (2 * sc[2] + t * (3 * sc[3] + t * 4 * sc[4]))

    T_M = mp.mpf("20.0")
    hm = T_M / N_m2
    m2u_hi = mp.mpf(0)
    for j in range(N_m2):
        tl = j * hm
        th = (j + 1) * hm
        tm = iv.mpf((tl + th) / 2)
        hw = iv.mpf((th - tl) / 2)
        ti = iv.mpf([tl, th])
        dx = iv.mpf([-hw.b, hw.b])
        # Centered Taylor enclosure of g(t) = S(t)*exp(-t)
        gm = eval_S(tm) * iv.exp(-tm)
        dgi = (eval_dS(ti) - eval_S(ti)) * iv.exp(-ti)
        gi = gm + dgi * dx
        if gi.b > m2u_hi:
            m2u_hi = gi.b

    # Exact monotone tail bound on [T_M, inf) (T_M = 20 > 4 so t^k * exp(-t) strictly decreasing for k = 0..4)
    T_M_iv = iv.mpf(T_M)
    tail_S = sum(abs(sc[k].b) * (T_M_iv**k) for k in range(5)) * iv.exp(-T_M_iv)
    if tail_S.b > m2u_hi:
        m2u_hi = tail_S.b

    M2 = 2 * g * iv.mpf([m2u_hi, m2u_hi])
    return adv, ep2, M2, min_P


# ==============================================================================
# 4. Run a single certified rung
# ==============================================================================
def certify_rung(name, z_s, flt, det_kind, det_params, theta_s, T_iv, lw_iv, dw_iv, z_fund_iv):
    iv = mp.iv
    z, theta = iv.mpf(z_s), iv.mpf(theta_s)
    a = iv.mpf("0.3")
    assert theta.b < iv.sqrt(1 / (2 * a)).a
    assert z.b < z_fund_iv.a
    dl_iv = iv.sqrt(1 - 2 * a * iv.mpf("0.18")) - lw_iv
    alpha, x_opt, b_max = alpha_exact_iv(z, theta, T_iv, dl_iv, dw_iv)
    assert alpha.b < 1
    T_eff = T_iv / (1 - alpha)

    Vw, V22, lam = flt["Vw"], flt["V22"], flt["lam"]
    if det_kind == "MB1":
        adv, ep2, M2, min_P = eval_mb1_iv(det_params["gamma"], det_params["cfrac"], Vw, V22)
    elif det_kind == "MB3":
        adv, ep2, M2, min_P = eval_mb3_iv(
            det_params["gamma"], det_params["b1"], det_params["b2"], det_params["b3"], Vw, V22
        )
    else:
        raise ValueError(det_kind)

    resp = lam**2 * ep2
    den = 1 - T_eff * z * lam**2 * M2
    assert den.a > 0, f"{name}: den <= 0: {den}"
    pen = T_eff * z**2 * resp / (2 * den)
    lb = z * adv - pen
    return {
        "name": name, "z": z, "alpha": alpha, "T_eff": T_eff, "flt": flt,
        "det_kind": det_kind, "det_params": det_params, "min_P": min_P,
        "adv": adv, "ep2": ep2, "resp": resp, "M2": M2, "den": den, "pen": pen, "lb": lb,
    }


def main():
    print("=" * 80)
    print("JOINT DETECTOR + OBEDIENT SMOOTHER OPTIMIZATION (WITNESS 5)")
    print("mpmath.mp.dps = 80, mpmath.iv.dps = 80 (strictly outward-rounded)")
    print("=" * 80)

    v0, T_comm, w = solve_witness5_mp()
    l_w = l_mp(w)
    d_w = d_mp(w)
    J_w = J_mp(w, T_comm)
    z_fund = J_mp(V_LO, T_comm) - F_FEE
    dl_18 = l_mp(V_LO) - l_w
    dl_22 = l_mp(V_HI) - l_w

    T_iv = iv_wrap(T_comm)
    w_iv = iv_wrap(w)
    lw_iv = iv_wrap(l_w)
    dw_iv = iv_wrap(d_w)
    z_fund_iv = iv_wrap(z_fund)

    print("\n--- 0. Witness 5 Primitives (dps=80) ---")
    print(f"v0      = {mp.nstr(v0, 22)}")
    print(f"T       = {mp.nstr(T_comm, 22)}")
    print(f"w       = {mp.nstr(w, 22)}")
    print(f"l_w     = {mp.nstr(l_w, 22)}")
    print(f"d_w     = {mp.nstr(d_w, 22)}")
    print(f"J(w)    = {mp.nstr(J_w, 22)}")
    print(f"z_fund  = {mp.nstr(z_fund, 22)}")
    print(f"dl(0.18)= {mp.nstr(dl_18, 22)}")
    print(f"dl(0.22)= {mp.nstr(dl_22, 22)}")

    # ------------------------------------------------------------------
    # Certify filters
    # ------------------------------------------------------------------
    # Baseline 2-pole filter
    flt_2p_w39 = certify_filter_2p_iv(
        "2-pole (baseline)",
        "0.9651503", "1.1227872", "0.3094870", "10.6378522", "0.48828039",
        w_iv, dw_iv,
    )

    # 3-pole signed smoother (optimized with MB1)
    flt_3p_mb1 = certify_filter_3p_iv(
        "3-pole signed (opt for MB1)",
        "0.9386367", "1.9714861", "-0.9616783", "0.2972017", "4.6157161", "2.0949303", "0.47137000",
        w_iv, dw_iv,
    )

    # 3-pole signed smoother (optimized with MB3)
    flt_3p_mb3 = certify_filter_3p_iv(
        "3-pole signed (opt for MB3)",
        "0.9398037", "1.9785417", "-0.9845646", "0.2971308", "4.4986304", "2.0912523", "0.47221000",
        w_iv, dw_iv,
    )

    # ------------------------------------------------------------------
    # Certify rungs
    # ------------------------------------------------------------------
    r0 = certify_rung(
        "Rung 0: baseline (2-pole + MB1)",
        "0.03754367", flt_2p_w39, "MB1",
        dict(gamma="2.9427633", cfrac="0.4629099"),
        "1.29099", T_iv, lw_iv, dw_iv, z_fund_iv,
    )

    r1 = certify_rung(
        "Rung 1: 2-pole + MB3 (pure detector upgrade)",
        "0.03769637", flt_2p_w39, "MB3",
        dict(gamma="4.5536530", b1="0.7724621", b2="0.0000642", b3="0.0760042"),
        "1.29099", T_iv, lw_iv, dw_iv, z_fund_iv,
    )

    r2 = certify_rung(
        "Rung 2: 3-pole signed + MB1 (pure smoother upgrade)",
        "0.03834957", flt_3p_mb1, "MB1",
        dict(gamma="3.0297761", cfrac="0.6017563"),
        "1.29099", T_iv, lw_iv, dw_iv, z_fund_iv,
    )

    r3 = certify_rung(
        "Rung 3: 3-pole signed + MB3 (joint upgrade)",
        "0.03814174", flt_3p_mb3, "MB3",
        dict(gamma="4.7078932", b1="0.9979371", b2="-0.0828788", b3="0.1066464"),
        "1.29099", T_iv, lw_iv, dw_iv, z_fund_iv,
    )

    w39_lb = mp.mpf(W39_LB_STR)
    w39_ub = mp.mpf(W39_UB_STR)

    print("\n" + "=" * 80)
    print("PART 1: RIGOROUSLY CERTIFIED UNIFORM LOWER BOUND LADDER (I = [0.18, 0.22])")
    print("=" * 80)

    rungs = [r0, r1, r2, r3]
    for r in rungs:
        flt = r["flt"]
        print(f"\n[{r['name']}]")
        print(f"  filter    = {flt['kind']}  ({flt['poly_cert']})")
        print(f"  params    = {flt['params']}")
        print(f"  det       = {r['det_kind']}  {r['det_params']}")
        if r["det_kind"] == "MB3":
            print(f"  min P(t) >= {mp.nstr(r['min_P'], 8)}  [phi'(d) >= 0 on [0, inf), phi in [0, 1]]")
        print(f"  z         = {fmt_lo(r['z'], 10)}  (funding slack = {mp.nstr(z_fund - r['z'].b, 8)})")
        print(f"  alpha(z) <= {fmt_hi(r['alpha'], 10)}   =>   T_eff <= {fmt_hi(r['T_eff'], 10)}")
        print(f"  poly c_i >= ({', '.join(fmt_lo(c, 6) for c in flt['coeffs'])})")
        if flt["kind"].startswith("3-pole"):
            print(f"  c3 + c2  >= {fmt_lo(flt['coeffs'][3] + flt['coeffs'][2], 8)}  [>0 => P4 > 0 on [1, inf)]")
            print(f"  min P4   >= {mp.nstr(flt['min_P4_01'], 8)}  on [0, 1]")
        print(f"  V'(u) ok  : mono >= {fmt_lo(flt['mono'], 8)}  [strictly increasing on I]")
        print(f"  V(0.18)   = [{fmt_lo(flt['V18'], 10)}, {fmt_hi(flt['V18'], 10)}]")
        print(f"  V(0.22)   = [{fmt_lo(flt['V22'], 10)}, {fmt_hi(flt['V22'], 10)}]")
        print(f"  V(w)      = [{fmt_lo(flt['Vw'], 10)}, {fmt_hi(flt['Vw'], 10)}]")
        print(f"  lam      <= {fmt_hi(flt['lam'], 10)}   (lam^2/Vw <= {fmt_hi(flt['lam']**2 / flt['Vw'], 6)})")
        print(f"  adv      >= {fmt_lo(r['adv'], 12)}")
        print(f"  E[phi'^2]<= {fmt_hi(r['ep2'], 12)}")
        print(f"  resp     <= {fmt_hi(r['resp'], 12)}")
        print(f"  M2^-     <= {fmt_hi(r['M2'], 12)}")
        print(f"  denom    >= {fmt_lo(r['den'], 12)}")
        print(f"  penalty  <= {fmt_hi(r['pen'], 12)}")
        gain = (r["lb"].a / w39_lb - 1) * 100
        print(f"  CERT LB  >= {fmt_lo(r['lb'], 14)}   ({mp.nstr(gain, 4)}% vs baseline)")

    best = max(rungs, key=lambda r: r["lb"].a)
    print("\n" + "=" * 80)
    print("PART 2: FINAL CERTIFIED BRACKET (vs BASELINE & BASELINE 2-POLE QP CEILING)")
    print("=" * 80)
    old_ratio = w39_ub / w39_lb
    new_ratio = w39_ub / best["lb"].a
    print(f"Baseline LB (certified):             {mp.nstr(w39_lb, 14)}")
    print(f"Joint LB (certified, Rung 3):        {fmt_lo(best['lb'], 14)}")
    print(f"Improvement vs baseline:             +{mp.nstr((best['lb'].a / w39_lb - 1) * 100, 4)}%")
    print(f"vs baseline 2-pole QP (0.00493857):  {mp.nstr(best['lb'].a / mp.mpf('0.00493857') * 100, 4)}%")
    print(f"Baseline UB (carried, 0.05*M(0.22)): {mp.nstr(w39_ub, 14)}")
    print(f"Bracket width:                      {mp.nstr(w39_ub - w39_lb, 10)} -> {mp.nstr(w39_ub - best['lb'].a, 10)}")
    print(f"Bracket ratio UB / LB:              {mp.nstr(old_ratio, 6)}x -> {mp.nstr(new_ratio, 6)}x")
    print(f"LB share of UB:                     {mp.nstr(w39_lb / w39_ub * 100, 4)}% -> {mp.nstr(best['lb'].a / w39_ub * 100, 4)}%")

    assert best["lb"].a > w39_lb, "Joint LB did not strictly beat the baseline!"
    assert r1["lb"].a > w39_lb, "Rung 1 (2-pole + MB3) did not beat the baseline!"
    assert r2["lb"].a > w39_lb, "Rung 2 (3-pole + MB1) did not beat the baseline!"
    assert r3["lb"].a > r2["lb"].a, "Rung 3 did not beat Rung 2!"
    print("\nALL ASSERTIONS PASSED (exit 0).")


if __name__ == "__main__":
    main()
