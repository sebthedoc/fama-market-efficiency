#!/usr/bin/env python3
"""Numerical verification for law4_gauss_floor.tex.

Model: Ornstein-Uhlenbeck fundamental dmu = -a mu dt + sqrt(Sigma) dW, order flow
dQ = x dt + sigma dB, exact Bayesian price p = E[mu | Q], pricing error e = mu - p,
capacity on demand (cost varkappa |x|, varkappa = sqrt(2k)).

Sections
  A  ray constants ell(k') and the tangent variance (closed forms at a = 0)
  B  exact accounting of the public-burst cycle of Theorem 1 (a > 0): V*ell/F -> 1
  C  pointwise and path check of the ray certificate (Lemma 2)
  D  Gaussianisation of a non-Gaussian deterministic shape at a > 0 (Theorem 3 mechanism)
  E  exact grid Bayes filter for time-homogeneous barrier rules (a > 0), at most 4 workers
Usage:  python3 verify_law4_gauss_floor.py            (A-D, then E)
        python3 verify_law4_gauss_floor.py --skipsim  (A-D only)
        python3 verify_law4_gauss_floor.py --quicksim (short E, for a smoke test)
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import sys, math, time
import numpy as np
from scipy import integrate, optimize, sparse
from scipy.stats import norm

SIG, SIGMA, A_MR, K = 1.0, 1.0, 0.25, 0.1          # sigma_z, Sigma, a, k
VK = math.sqrt(2 * K)                               # varkappa
V0 = SIGMA / (2 * A_MR)
FAILS = []


def check(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + ("  " + detail if detail else ""))
    if not ok:
        FAILS.append(name)


def Afun(v, a=A_MR, S=SIGMA):
    return S - 2 * a * v


def theta(v, kp):
    """(1 - sqrt(2 k'/v))^+"""
    return max(0.0, 1.0 - math.sqrt(2 * kp / v)) if v > 0 else 0.0


def Hfun(v, kp, a=A_MR, S=SIGMA):
    A = Afun(v, a, S)
    return SIG * theta(v, kp) * math.sqrt(A) if A > 0 else 0.0


def ell(kp, a=A_MR, S=SIGMA):
    """sup_v H(v)/v and its maximiser, v in (2k', V0)."""
    V0_ = S / (2 * a) if a > 0 else 1e9
    lo, hi = 2 * kp * (1 + 1e-9), (min(V0_ * (1 - 1e-9), 1e6))
    f = lambda v: -Hfun(v, kp, a, S) / v
    grid = np.linspace(lo, hi, 20001)
    vals = np.array([-f(v) for v in grid])
    i = int(np.argmax(vals))
    r = optimize.minimize_scalar(f, bounds=(grid[max(i - 1, 0)], grid[min(i + 1, len(grid) - 1)]),
                                 method="bounded", options={"xatol": 1e-13})
    return -r.fun, r.x


# --------------------------------------------------------------------------- A
def section_A():
    print("\n== A. ray constants ==")
    c0 = SIG * math.sqrt(SIGMA)
    for name, kp in (("committed-like k", K), ("Gaussian on demand 2k/pi", 2 * K / math.pi),
                     ("deterministic shape k/3", K / 3)):
        l0, v0 = ell(kp, a=1e-9)
        print(f"  a=0   k'={kp:.6f} ({name}): ell={l0:.8f}  v*={v0:.6f}  closed form "
              f"ell={c0 * 2 / (27 * kp):.8f}, v*={9 * kp / 2:.6f}")
        check(f"closed form of ell at a=0, {name}", abs(l0 - c0 * 2 / (27 * kp)) < 1e-6 * l0)
    out = {}
    for name, kp in (("2k/pi", 2 * K / math.pi), ("k/3", K / 3)):
        l, v = ell(kp)
        out[name] = (l, v)
        print(f"  a={A_MR}  k'={name}: ell={l:.8f}  tangent variance v*={v:.8f}  1/ell={1 / l:.8f}")
    ratio = out["k/3"][0] / out["2k/pi"][0]
    print(f"  ell(k/3)/ell(2k/pi) at a={A_MR}: {ratio:.6f}  (a=0: 2/(pi/3 * ... ) = {(2 / (27 * K / 3)) / (2 / (27 * 2 * K / math.pi)):.6f}, i.e. 2k/pi over k/3 = 6/pi)")
    # public-regime lower constant of Theorem public(2): 2k/(sigma sqrt(Sigma-4ak))
    low = 2 * K / (SIG * math.sqrt(SIGMA - 4 * A_MR * K))
    print(f"  public-regime lower constant 2k/(sigma sqrt(Sigma-4ak)) = {low:.6f} per unit F")
    check("lower constant < Gaussian upper constant", low < 1 / out["2k/pi"][0])
    return out


# --------------------------------------------------------------------------- B
def pulse_integrals(b, vlo, vhi, a=A_MR, S=SIGMA):
    """Constant beta (b = beta^2/sigma^2) lowering v from vhi to vlo.  Returns time, int v dt,
    net surplus int beta (v - varkappa sqrt(2v/pi)) dt."""
    den = lambda v: b * v * v + 2 * a * v - S
    assert den(vlo) > 0
    kw = dict(epsabs=0, epsrel=1e-13, limit=500)
    t = integrate.quad(lambda v: 1.0 / den(v), vlo, vhi, **kw)[0]
    iv = integrate.quad(lambda v: v / den(v), vlo, vhi, **kw)[0]
    rev = SIG * math.sqrt(b) * iv
    cost = SIG * math.sqrt(b) * VK * math.sqrt(2 / math.pi) * integrate.quad(
        lambda v: math.sqrt(v) / den(v), vlo, vhi, **kw)[0]
    return t, iv, rev - cost


def silent_integrals(vlo, vhi, a=A_MR, S=SIGMA):
    """beta = 0, v rising from vlo to vhi."""
    t = integrate.quad(lambda v: 1.0 / (S - 2 * a * v), vlo, vhi, epsabs=0, epsrel=1e-13)[0]
    iv = integrate.quad(lambda v: v / (S - 2 * a * v), vlo, vhi, epsabs=0, epsrel=1e-13)[0]
    return t, iv


def cycle(F, vh, lellG, a=A_MR):
    """Public-burst cycle of Theorem 1.  Returns (n, V, Pi, shares)."""
    eps2 = F * F / 10.0
    hnom = F ** 9
    bp = 1.0 / (eps2 * hnom)
    tp, ivp, Np = pulse_integrals(bp, eps2, 2 * eps2, a)               # one maintenance pulse
    ts, ivs = silent_integrals(eps2, 2 * eps2, a)                        # one silent interval
    bD = 1.0 / (eps2 * hnom)
    tD, ivD, ND = pulse_integrals(bD, eps2, vh, a)                       # dump from vh to eps2
    tR, ivR = silent_integrals(eps2, vh, a)                              # ramp back to vh
    cvh = SIG * math.sqrt(Afun(vh, a))
    Phih = cvh * (1 - VK * math.sqrt(2 / (math.pi * vh)))                # harvest flow
    TH = 1.0 / F
    num = (Phih - F) * TH + ND - F * (tD + tR)
    den = F * (ts + tp) - Np
    n = math.floor(num / den)
    assert n > 0
    P = TH + tD + n * (ts + tp) + tR
    W = Phih * TH + ND + n * Np
    IV = vh * TH + ivD + n * (ivs + ivp) + ivR
    return n, IV / P, W / P, dict(harvest=TH / P, pulses_cost_rate=-n * Np / P, dump=ND, per_pulse=Np, tp=tp)


def section_B(res):
    print("\n== B. public-burst cycle (Theorem 1) at a>0, exact accounting ==")
    lG, vh = res["2k/pi"]
    print(f"  Gaussian harvest: v_h={vh:.6f}, ell_G={lG:.8f}; predicted V/F -> 1/ell_G = {1 / lG:.6f}")
    rows = []
    for F in (0.1, 0.05, 0.02, 0.01, 0.005, 0.002):
        n, V, Pi, sh = cycle(F, vh, lG)
        rows.append((F, V / F, Pi / F))
        print(f"  F={F:<6} n={n:.3e}  V/F={V / F:.6f}  V*ell/F={V * lG / F:.6f}  Pi/F={Pi / F:.9f}  "
              f"harvest share={sh['harvest']:.3e}  pulse cost rate/F={sh['pulses_cost_rate'] / F:.2e}")
        check(f"Pi >= F at F={F}", Pi >= F * (1 - 1e-9))
        check(f"V*ell/F >= 1 (ray bound) at F={F}", V * lG / F >= 1.0 - 1e-9)
    # convergence: V*ell/F - 1 should shrink linearly in F
    gaps = [(F, v * lG - 1) for F, v, _ in rows]
    print("  V*ell/F - 1 :", ", ".join(f"F={F}: {g:.3e}" for F, g in gaps))
    check("V*ell/F - 1 -> 0 as F -> 0", gaps[-1][1] < gaps[0][1] and abs(gaps[-1][1]) < 5e-3)
    # lower bound inside the Gaussian linear class: V >= F/ell_G (Lemma 2 with k' = 2k/pi)
    check("no cycle beats the ray F/ell_G", all(v * lG >= 1 - 1e-6 for _, v, _ in rows))
    low = 2 * K / (SIG * math.sqrt(SIGMA - 4 * A_MR * K))
    check("cycle respects the public-regime lower bound 2kF/(sigma sqrt(Sigma-4ak))",
          all(v >= low for _, v, _ in rows))


# --------------------------------------------------------------------------- C
def section_C():
    print("\n== C. ray certificate (Lemma 2) ==")
    rng = np.random.default_rng(12345)
    worst = 0.0
    for kp in (K, 2 * K / math.pi, K / 3):
        l, _ = ell(kp)
        for a in (A_MR, 0.1, 0.5):
            l, _ = ell(kp, a=a)
            V0_ = SIGMA / (2 * a)
            for _ in range(4000):
                v = rng.uniform(1e-4, V0_ * 0.999)
                A = Afun(v, a)
                y = rng.uniform(0, 3 * A) if rng.random() < 0.7 else rng.uniform(0, A)
                flow = SIG * math.sqrt(y) * theta(v, kp)
                q = SIG * theta(v, kp) / (2 * math.sqrt(A))
                slack = l * v - q * (A - y) - flow          # must be >= 0
                worst = min(worst, slack)
    check("pointwise: flow <= ell v - q(v) v'  (worst slack {:.2e})".format(worst), worst > -1e-10)
    # path check with random and bang-bang schedules
    worst_path = 1e9
    for kp in (2 * K / math.pi, K / 3):
        l, vt = ell(kp)
        for trial in range(30):
            dt, Hh = 2e-3, 400.0
            nstep = int(Hh / dt)
            v = rng.uniform(0.05, 1.5)
            G = lambda u: integrate.quad(lambda s: SIG * theta(s, kp) / (2 * math.sqrt(Afun(s))), 0, u)[0]
            v0 = v
            sf = sv = 0.0
            mode = trial % 3
            for i in range(nstep):
                A = Afun(v)
                if mode == 0:
                    y = A if rng.random() < 0.5 else 0.0
                elif mode == 1:
                    y = A * (1.0 if v > vt else 0.0)
                else:
                    y = A * rng.uniform(0, 1)
                sf += SIG * math.sqrt(y) * theta(v, kp) * dt
                sv += v * dt
                v = min(max(v + (A - y) * dt, 1e-9), V0 * 0.9999)
            gap = sf / Hh - l * sv / Hh
            bound = (G(v0) - G(v)) / Hh
            worst_path = min(worst_path, bound - gap)
    check("paths: avg flow - ell avg v <= (G(v0)-G(vH))/H (min margin {:.2e})".format(worst_path),
          worst_path > -2e-3)


# --------------------------------------------------------------------------- D
def tv_uniform_gauss(ell_, s, n=200001):
    """density of Uniform[-ell,ell] convolved with N(0,s): returns variance, TV."""
    sd = math.sqrt(s)
    e = np.linspace(-(ell_ + 12 * sd), ell_ + 12 * sd, n)
    rho = (norm.cdf((e + ell_) / sd) - norm.cdf((e - ell_) / sd)) / (2 * ell_)
    tv = np.sum(np.abs(np.diff(rho)))
    var = ell_ ** 2 / 3 + s
    return var, tv


def section_D():
    print("\n== D. a>0: a non-Gaussian shape is Gaussianised (cumulants decay like e^{-n a t}) ==")
    a = A_MR
    L0 = 0.8
    s = 0.0
    prev = None
    ok = True
    tgt = math.sqrt(2 / math.pi)
    y = 0.4 * SIGMA                      # constant revenue schedule c^2/sigma^2 = y
    dt = 0.01
    t = 0.0
    rows = []
    for step in range(0, 1500):
        # s' = Sigma - y - 2 a s   (classical solution as long as Sigma - y >= 0)
        s += (SIGMA - y - 2 * a * s) * dt
        t += dt
        if step in (0, 100, 300, 600, 1000, 1499):
            ell_ = L0 * math.exp(-a * t)
            var, tv = tv_uniform_gauss(ell_, s)
            r = math.sqrt(var) * tv
            rows.append((t, var, r))
            print(f"  t={t:6.2f}  variance={var:.5f}  sqrt(v)*TV={r:.6f}  (Gaussian {tgt:.6f}, uniform {1 / math.sqrt(3):.6f})")
    check("sqrt(v) TV increases towards sqrt(2/pi)", all(rows[i][2] < rows[i + 1][2] for i in range(len(rows) - 1))
          and abs(rows[-1][2] - tgt) < 5e-3)
    # static (Theorem 3 (iii)) consequence: Gaussianisation closes the constants
    l_g, _ = ell(2 * K / math.pi)
    l_s, _ = ell(K / 3)
    print(f"  constants at a={A_MR}: 1/ell_(2k/pi)={1 / l_g:.5f}   1/ell_(k/3)={1 / l_s:.5f}   ratio={l_s / l_g:.4f}")


# --------------------------------------------------------------------------- E
def build_kernel(mu, a, dt, S):
    dx = mu[1] - mu[0]
    s = math.sqrt(S * (1 - math.exp(-2 * a * dt)) / (2 * a)) if a > 0 else math.sqrt(S * dt)
    w = int(math.ceil(6 * s / dx)) + 2
    N = len(mu)
    rows, cols, vals = [], [], []
    for j in range(N):
        m = math.exp(-a * dt) * mu[j]
        lo, hi = max(0, j - w - 2), min(N, j + w + 3)
        idx = np.arange(lo, hi)
        wt = norm.cdf((mu[idx] + dx / 2 - m) / s) - norm.cdf((mu[idx] - dx / 2 - m) / s)
        wt = wt / wt.sum()
        rows.append(idx)
        cols.append(np.full(len(idx), j))
        vals.append(wt)
    return sparse.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, N)), s


def run_filter(cfg):
    """Exact grid Bayes filter, one insider, rule x = phi(mu - p) with p the posterior mean.
    cfg: dict(rule, a, k, M, L, beta, T, dt, seed)."""
    a, k = cfg["a"], cfg["k"]
    vk = math.sqrt(2 * k)
    dt, T = cfg["dt"], cfg["T"]
    dx = 0.01
    mu = np.arange(-6.0, 6.0 + dx / 2, dx)
    Kmat, s = build_kernel(mu, a, dt, SIGMA)
    rng = np.random.default_rng(cfg["seed"])
    rule = cfg["rule"]

    def phi(e):
        if rule == "linear":
            return cfg["beta"] * e
        return cfg["M"] * np.sign(e) * np.maximum(np.abs(e) - cfg["L"], 0.0)

    # start: stationary Gaussian prior for mu, true mu from it
    pi = np.exp(-mu ** 2 / (2 * V0))
    pi /= pi.sum()
    mut = rng.normal(0, math.sqrt(V0))
    nstep = int(T / dt)
    burn = int(0.1 * nstep)
    B = 2000
    acc = np.zeros(5)           # e2, flow, c2, v, count in current batch
    batches = []
    sq = math.sqrt(dt)
    for i in range(nstep):
        p = pi @ mu
        e_grid = mu - p
        h = phi(e_grid)
        et = mut - p
        xt = float(phi(np.array([et]))[0])
        dQ = xt * dt + SIG * sq * rng.standard_normal()
        v = float(pi @ (e_grid ** 2))
        c = float(pi @ (e_grid * h))
        if i >= burn:
            acc[0] += et * et
            acc[1] += xt * et - vk * abs(xt)
            acc[2] += c * c
            acc[3] += v
            acc[4] += 1
            if acc[4] == B:
                batches.append(acc[:4] / acc[4])
                acc[:] = 0
        ll = h * dQ / SIG ** 2 - 0.5 * h * h * dt / SIG ** 2
        ll -= ll.max()
        pi = pi * np.exp(ll)
        pi /= pi.sum()
        pi = Kmat @ pi
        pi /= pi.sum()
        mut = math.exp(-a * dt) * mut + s * rng.standard_normal()
    b = np.array(batches)
    m = b.mean(0)
    se = b.std(0, ddof=1) / math.sqrt(len(b))
    return dict(cfg=cfg, V=m[0], V_se=se[0], Pi=m[1], Pi_se=se[1], c2=m[2] / SIG ** 2, vfilt=m[3])


def section_E(quick=False):
    import multiprocessing as mp
    print("\n== E. exact grid filter, time-homogeneous barrier and linear rules, a>0 (<= 4 workers) ==")
    T = 100.0 if quick else 2000.0
    base = dict(a=A_MR, k=K, dt=1e-3, T=T)
    cfgs = []
    # validation: linear Gaussian profile at V=0.8
    Vt = 0.8
    beta = SIG * math.sqrt(Afun(Vt)) / Vt
    cfgs.append(dict(base, rule="linear", beta=beta, seed=1, tag="lin V=0.8"))
    cfgs.append(dict(base, rule="linear", beta=SIG * math.sqrt(Afun(0.2)) / 0.2, seed=2, tag="lin V=0.2"))
    for L in (0.1, 0.2, 0.3, 0.4, 0.5, 0.65, 0.8, 1.0):
        for M in (10.0, 20.0):
            cfgs.append(dict(base, rule="barrier", L=L, M=M, seed=int(100 * L + M), tag=f"barrier L={L} M={M:g}"))
    t0 = time.time()
    with mp.Pool(4) as pool:
        out = pool.map(run_filter, cfgs, chunksize=1)
    print(f"  ({time.time() - t0:.0f} s)")
    # validation of the filter
    r = out[0]
    VG = Vt
    PiG = SIG * math.sqrt(Afun(VG)) * (1 - VK * math.sqrt(2 / (math.pi * VG)))
    print(f"  linear rule target V=0.8: sim V={r['V']:.4f}+-{r['V_se']:.4f} (theory 0.8000), "
          f"Pi={r['Pi']:.4f}+-{r['Pi_se']:.4f} (theory {PiG:.4f})")
    check("filter reproduces the linear Gaussian profile (V)", abs(r['V'] - VG) < 4 * r['V_se'] + 0.02)
    check("filter reproduces the linear Gaussian profile (Pi)", abs(r['Pi'] - PiG) < 4 * r['Pi_se'] + 0.02)
    r = out[1]
    VG2 = 0.2
    PiG2 = SIG * math.sqrt(Afun(VG2)) * (1 - VK * math.sqrt(2 / (math.pi * VG2)))
    print(f"  linear rule target V=0.2: sim V={r['V']:.4f}+-{r['V_se']:.4f}, Pi={r['Pi']:.4f}+-{r['Pi_se']:.4f} (theory {PiG2:.4f})")
    print("  innovations identity E c^2/sigma^2 = Sigma - 2 a V and V = E v (filter):")
    for r in out:
        lhs = r['c2']
        rhs = SIGMA - 2 * A_MR * r['V']
        print(f"    {r['cfg']['tag']:<22} V={r['V']:.4f}+-{r['V_se']:.4f}  Vfilter={r['vfilt']:.4f}  Pi={r['Pi']:+.4f}+-{r['Pi_se']:.4f}  "
              f"Ec2={lhs:.3f} vs {rhs:.3f}   Phi_G(V)={SIG * math.sqrt(max(Afun(r['V']), 0)) * (1 - VK * math.sqrt(2 / (math.pi * r['V']))):+.4f}"
              f"  Phi_k/3(V)={SIG * math.sqrt(max(Afun(r['V']), 0)) * (1 - math.sqrt(2 * K / (3 * r['V']))):+.4f}")
    bar = [r for r in out if r['cfg']['rule'] == 'barrier']
    # best Pi/V ratio over the barrier family and over variance below fixed levels
    best = max(bar, key=lambda r: r['Pi'] / r['V'])
    lG, _ = ell(2 * K / math.pi)
    lS, _ = ell(K / 3)
    print(f"  max Pi/V over the barrier family: {best['Pi'] / best['V']:.4f} ({best['cfg']['tag']});  "
          f"ell_G={lG:.4f}, ell_(k/3)={lS:.4f}")
    low = [r for r in bar if r['V'] < 4 * K / math.pi]
    pos = [r for r in low if r['Pi'] > 2 * r['Pi_se'] + 1e-3]
    print(f"  barrier runs with V < 4k/pi={4 * K / math.pi:.4f}: {len(low)};  of these with Pi>0 (2 s.e.): {len(pos)}")
    for r in pos:
        print("     ", r['cfg']['tag'], f"V={r['V']:.4f} Pi={r['Pi']:.4f}")
    low3 = [r for r in bar if r['V'] < 2 * K / 3]
    pos3 = [r for r in low3 if r['Pi'] > 2 * r['Pi_se'] + 1e-3]
    print(f"  barrier runs with V < 2k/3={2 * K / 3:.4f}: {len(low3)};  with Pi>0: {len(pos3)}")
    check("no barrier run has positive surplus at V < 2k/3", len(pos3) == 0)
    check("innovations identity holds in all runs (|diff| < 0.03)",
          all(abs(r['c2'] - (SIGMA - 2 * A_MR * r['V'])) < 0.03 * max(1, SIGMA) for r in out))
    return out


if __name__ == "__main__":
    res = section_A()
    section_B(res)
    section_C()
    section_D()
    if "--skipsim" not in sys.argv:
        section_E(quick="--quicksim" in sys.argv)
    print("\nFAILED:" if FAILS else "\nALL CHECKS PASSED", FAILS if FAILS else "")
    sys.exit(1 if FAILS else 0)
