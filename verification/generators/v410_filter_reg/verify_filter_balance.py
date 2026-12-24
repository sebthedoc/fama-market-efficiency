"""Checks for Part I of nonlinear_filter_reg.tex (bounded nonlinear order-flow channel, S > 0).

(a) numerical (spectral) check of the gauge identity  e^{phi} Lstar_gauge(e^{-phi} rho) = Lstar rho
(b) grid filter with public feedback h(x, p_t) = tanh(kap (x - p_t)), p_t = posterior mean:
    pathwise entropy balance, Fisher bound, |log f| <= C(1+x^2), 2 I_t <= kap^2 V_t
(c) Girsanov-Jensen lower envelope for the frozen equation (h = 0)
Deterministic seed. Run: python3 verify_filter_balance.py
"""
import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import numpy as np
from scipy.linalg import solve_banded


def gauge_identity(S=0.7, a=0.4):
    """max residual of the gauge identity on a grid, spectral-accuracy derivatives via FFT on a
    periodised window (all test functions are smooth and the window is wide)."""
    n = 4096
    x = np.linspace(-20, 20, n, endpoint=False)
    kx = 2 * np.pi * np.fft.fftfreq(n, d=x[1] - x[0])
    D = lambda f: np.real(np.fft.ifft(1j * kx * np.fft.fft(f)))
    env = np.exp(-x**2 / 3)
    phi = (0.8 * np.sin(1.3 * x) + 0.5 * np.tanh(x)) * np.exp(-x**2 / 12)
    rho = env * (2 + np.cos(2 * x))
    b = -a * x + 0.3 * np.tanh(x)   # only enters through products that vanish at the window edge
    r = np.exp(-phi) * rho
    cbar = S / 2 * (D(phi)**2 - D(D(phi))) - b * D(phi)
    gauge = S / 2 * D(D(r)) - D((b - S * D(phi)) * r) + cbar * r
    target = S / 2 * D(D(rho)) - D(b * rho)
    return float(np.max(np.abs(np.exp(phi) * gauge - target)))


def fp_matrices(x, dt, a, S, b0):
    """Crank-Nicolson for f_t = S/2 f'' - (b f)', conservative central differences."""
    n, dx = len(x), x[1] - x[0]
    b = -a * x + b0(x)
    lo = np.zeros(n); di = np.zeros(n); up = np.zeros(n)
    # (L f)_i = S/2 (f_{i+1}-2f_i+f_{i-1})/dx^2 - (b_{i+1}f_{i+1}-b_{i-1}f_{i-1})/(2dx)
    di[:] = -S / dx**2
    up[:-1] = S / (2 * dx**2) - b[1:] / (2 * dx)      # coefficient of f_{i+1} in row i
    lo[1:] = S / (2 * dx**2) + b[:-1] / (2 * dx)      # coefficient of f_{i-1} in row i
    return lo, di, up


def apply_L(lo, di, up, f):
    out = di * f
    out[:-1] += up[:-1] * f[1:]
    out[1:] += lo[1:] * f[:-1]
    return out


def run_filter(dt, T=1.0, seed=7, a=0.5, S=1.0, kap=1.5, amp=1.2):
    rng = np.random.default_rng(seed)
    x = np.linspace(-12, 12, 1601)
    dx = x[1] - x[0]
    b0 = lambda z: 0.3 * np.tanh(z)
    db0 = lambda z: 0.3 / np.cosh(z)**2
    lo, di, up = fp_matrices(x, dt, a, S, b0)
    ab = np.zeros((3, len(x)))
    ab[0, 1:] = -0.5 * dt * up[:-1]
    ab[1, :] = 1 - 0.5 * dt * di
    ab[2, :-1] = -0.5 * dt * lo[1:]
    # initial law: two-component Gaussian mixture (C^2, Gaussian envelopes, linear score growth)
    g = lambda m, v: np.exp(-(x - m)**2 / (2 * v)) / np.sqrt(2 * np.pi * v)
    f = 0.6 * g(-0.8, 0.5) + 0.4 * g(1.1, 0.5)
    f /= f.sum() * dx
    mu = rng.choice([-0.8, 1.1], p=[0.6, 0.4]) + np.sqrt(0.5) * rng.standard_normal()
    n = int(round(T / dt))
    # fine substeps for the true signal are not needed: Euler at dt
    ent = lambda q: -np.sum(q * np.log(q)) * dx
    H0 = ent(f); intI = intP = M = 0.0
    maxJ = 0.0; maxratio = 0.0; maxlog = 0.0; minf = np.inf
    for i in range(n):
        m = np.sum(x * f) * dx
        h = amp * np.tanh(kap * (x - m))
        hbar = np.sum(h * f) * dx
        u = h - hbar
        V = np.sum((x - m)**2 * f) * dx
        I = 0.5 * np.sum(u**2 * f) * dx
        fx = np.gradient(f, dx)
        J = np.sum(fx**2 / f) * dx
        P = np.sum((-a + db0(x)) * f) * dx + 0.5 * S * J
        gg = -np.sum(f * np.log(f) * u) * dx
        maxJ = max(maxJ, J)
        maxratio = max(maxratio, 2 * I / ((amp * kap)**2 * V))
        core = np.abs(x) <= 8
        maxlog = max(maxlog, np.max(np.abs(np.log(f[core])) / (1 + x[core]**2)))
        # observation increment (true drift uses the same public p_t = m)
        dB = np.sqrt(dt) * rng.standard_normal()
        dY = amp * np.tanh(kap * (mu - m)) * dt + dB
        dBbar = dY - hbar * dt
        intI += I * dt; intP += P * dt; M += gg * dBbar
        # signal step
        mu += (-a * mu + b0(mu)) * dt + np.sqrt(S * dt) * rng.standard_normal()
        # correction then prediction
        f = f * np.exp(h * dY - 0.5 * h**2 * dt)
        f /= f.sum() * dx
        rhs = f + 0.5 * dt * apply_L(lo, di, up, f)
        f = solve_banded((1, 1), ab, rhs)
        f = np.maximum(f, 1e-300)
        f /= f.sum() * dx
    HT = ent(f)
    lhs = HT - H0 + intI
    rhs_ = intP + M
    return dict(dt=dt, lhs=lhs, rhs=rhs_, resid=lhs - rhs_, M=M, intI=intI, intP=intP,
                maxJ=maxJ, maxratio=maxratio, maxlog=maxlog)


def lower_envelope(T=1.0, a=0.5, S=1.0):
    """frozen equation with h = 0: r_t(x) >= k0 exp(-M'T - M^2 T/(2S) - e^{2|a|T}(x^2+ST)/(2 s0))."""
    x = np.linspace(-12, 12, 1601); dx = x[1] - x[0]; dt = 1e-3
    b0 = lambda z: 0.3 * np.tanh(z)
    lo, di, up = fp_matrices(x, dt, a, S, b0)
    ab = np.zeros((3, len(x)))
    ab[0, 1:] = -0.5 * dt * up[:-1]; ab[1, :] = 1 - 0.5 * dt * di; ab[2, :-1] = -0.5 * dt * lo[1:]
    s0 = 0.5
    f = np.exp(-x**2 / (2 * s0)) / np.sqrt(2 * np.pi * s0)
    k0 = 1 / np.sqrt(2 * np.pi * s0)
    Mb, Mc = 0.3, abs(a) + 0.3
    worst = np.inf
    for i in range(int(round(T / dt))):
        f = solve_banded((1, 1), ab, f + 0.5 * dt * apply_L(lo, di, up, f))
        t = (i + 1) * dt
        bound = k0 * np.exp(-Mc * t - Mb**2 * t / (2 * S) - np.exp(2 * abs(a) * t) * (x**2 + S * t) / (2 * s0))
        core = np.abs(x) <= 6
        worst = min(worst, np.min(np.log(f[core]) - np.log(bound[core])))
    return worst


if __name__ == "__main__":
    ga = gauge_identity()
    print("(a) gauge identity max residual (spectral derivatives): %.2e" % ga)
    assert ga < 1e-8
    print("(b) pathwise entropy balance, feedback channel h = 1.2 tanh(1.5 (x - m_t)), a=0.5, S=1, b0 = 0.3 tanh")
    for dt in [2e-3, 5e-4, 1.25e-4]:
        for seed in [7, 11]:
            o = run_filter(dt, seed=seed)
            print("  dt=%.2e seed=%2d  H_T-H_0+int I = %+.5f   int P + M = %+.5f   resid = %+.2e   "
                  "max J = %.3f  max 2I/(l^2 V) = %.3f  max|log f|/(1+x^2) = %.2f"
                  % (dt, seed, o['lhs'], o['rhs'], o['resid'], o['maxJ'], o['maxratio'], o['maxlog']))
            assert o['maxratio'] <= 1 + 1e-9
    assert abs(o['resid']) < 2e-2
    w = lower_envelope()
    print("(c) min over t<=1, |x|<=6 of log r - log(lower envelope) = %+.4f (must be >= 0)" % w)
    assert w >= 0
    print("ALL CHECKS PASSED")
