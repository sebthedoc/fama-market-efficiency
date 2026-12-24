// Certificate B: independent check of the free-boundary solution.
//
// Arithmetic: own intervals of IEEE binary64 numbers; every +,-,*,/,sqrt result is widened by one
// unit in the last place on each side.  No library code besides nextafter and sqrt.
// Differences from certificate A: state (g, Delta, z = -g W_+') in r = sqrt(1-p) (not (g/r, Delta, -W_+')),
// short expansion at r=0 with an invariant tube, Taylor method of order 10 in mean-value (Lohner) form,
// Poincare-Miranda for the three unknowns (not Krawczyk).
//
// build: clang++ -std=c++17 -O2 -ffp-contract=off -fno-fast-math -o cert_b cert_b.cpp
// usage: ./cert_b KN KD Gamma0 Delta0 pstar0        (kappa^2 = KN/KD)
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

static void must(bool c, const char *msg) {
  if (!c) { std::printf("CHECK FAILED: %s\n", msg); std::exit(1); }
}

// ------------------------------------------------------------------ intervals
static inline double dn(double x) { return std::nextafter(x, -HUGE_VAL); }
static inline double up(double x) { return std::nextafter(x, HUGE_VAL); }
struct I {
  double l, h;
  I() : l(0), h(0) {}
  I(double x) : l(x), h(x) {}
  I(double a, double b) : l(a), h(b) {}
  double mid() const { return 0.5 * l + 0.5 * h; }
  double mag() const { return std::max(std::fabs(l), std::fabs(h)); }
  bool finite() const { return std::isfinite(l) && std::isfinite(h) && l <= h; }
  bool in(const I &o) const { return o.l <= l && h <= o.h; }
};
static inline I fin(double l, double h) {  // no non-finite number is ever passed on
  must(std::isfinite(l) && std::isfinite(h), "non-finite result");
  return I(l, h);
}
static inline bool zero(const I &a) { return a.l == 0 && a.h == 0; }
static inline I operator+(const I &a, const I &b) {
  if (zero(a)) return b;
  if (zero(b)) return a;
  return fin(dn(a.l + b.l), up(a.h + b.h));
}
static inline I operator-(const I &a) { return I(-a.h, -a.l); }
static inline I operator-(const I &a, const I &b) { return a + (-b); }
static inline I operator*(const I &a, const I &b) {
  if (zero(a) || zero(b)) return I(0);
  double p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, s = a.h * b.h;
  must(std::isfinite(p) && std::isfinite(q) && std::isfinite(r) && std::isfinite(s), "non-finite result");
  return fin(dn(std::min(std::min(p, q), std::min(r, s))), up(std::max(std::max(p, q), std::max(r, s))));
}
static inline I operator/(const I &a, const I &b) {
  must(b.l > 0 || b.h < 0, "division by an interval containing zero");
  if (zero(a)) return I(0);
  double p = a.l / b.l, q = a.l / b.h, r = a.h / b.l, s = a.h / b.h;
  must(std::isfinite(p) && std::isfinite(q) && std::isfinite(r) && std::isfinite(s), "non-finite result");
  return fin(dn(std::min(std::min(p, q), std::min(r, s))), up(std::max(std::max(p, q), std::max(r, s))));
}
static inline I isqrt(const I &a) {
  must(a.l >= 0, "square root");
  return fin(dn(std::sqrt(a.l)), up(std::sqrt(a.h)));
}
static inline I hull(const I &a, const I &b) { return I(std::min(a.l, b.l), std::max(a.h, b.h)); }
static I iexp_small(const I &x) {  // |x| <= 1/10
  must(x.mag() <= 0.1, "exp argument");
  I x2 = x * x, x3 = x2 * x;
  double m = x.mag();
  double rem = up(up(up(m * m) * m) * m / 12.0);
  return I(1) + x + x2 / I(2) + x3 / I(6) + I(-rem, rem);
}

// ------------------------------------------------------------------ constants
static I A_, M_, KAP, H0;

// ------------------------------------------------------------------ first-order duals
constexpr int ND = 8;
struct D {
  I v;
  std::array<I, ND> d{};
  D() {}
  D(double x) : v(x) {}
  D(const I &x) : v(x) {}
};
static inline D operator+(const D &a, const D &b) { D r(a.v + b.v); for (int i = 0; i < ND; i++) r.d[i] = a.d[i] + b.d[i]; return r; }
static inline D operator-(const D &a, const D &b) { D r(a.v - b.v); for (int i = 0; i < ND; i++) r.d[i] = a.d[i] - b.d[i]; return r; }
static inline D operator*(const D &a, const D &b) { D r(a.v * b.v); for (int i = 0; i < ND; i++) r.d[i] = a.v * b.d[i] + a.d[i] * b.v; return r; }
static inline D operator/(const D &a, const D &b) {
  D r(a.v / b.v);
  for (int i = 0; i < ND; i++) r.d[i] = (a.d[i] - r.v * b.d[i]) / b.v;
  return r;
}

// ------------------------------------------------------------------ truncated power series
constexpr int KMAX = 10;  // order of the integrator
template <class T> struct Jet {
  std::array<T, KMAX + 1> c{};
  int n = 1;
  Jet() {}
  Jet(double x, int len) : n(len) { c[0] = T(x); }
  Jet(const I &x, int len) : n(len) { c[0] = T(x); }
};
template <class T> Jet<T> operator+(const Jet<T> &a, const Jet<T> &b) { Jet<T> r; r.n = a.n; for (int k = 0; k < a.n; k++) r.c[k] = a.c[k] + b.c[k]; return r; }
template <class T> Jet<T> operator-(const Jet<T> &a, const Jet<T> &b) { Jet<T> r; r.n = a.n; for (int k = 0; k < a.n; k++) r.c[k] = a.c[k] - b.c[k]; return r; }
template <class T> Jet<T> operator*(const Jet<T> &a, const Jet<T> &b) {
  Jet<T> r; r.n = a.n;
  for (int k = 0; k < a.n; k++) { T s = a.c[0] * b.c[k]; for (int j = 1; j <= k; j++) s = s + a.c[j] * b.c[k - j]; r.c[k] = s; }
  return r;
}
template <class T> Jet<T> operator/(const Jet<T> &a, const Jet<T> &b) {
  Jet<T> r; r.n = a.n;
  for (int k = 0; k < a.n; k++) { T s = a.c[k]; for (int j = 1; j <= k; j++) s = s - b.c[j] * r.c[k - j]; r.c[k] = s / b.c[0]; }
  return r;
}

// ------------------------------------------------------------------ the right-hand sides
enum Sys { TWO, TWOQ, ONE, ONEQ };
static int dimOf(Sys s) { return s == TWO ? 4 : s == TWOQ ? 8 : s == ONE ? 3 : 6; }

template <class T> void rhs(Sys sys, const Jet<T> &t, const Jet<T> *y, Jet<T> *f) {
  int n = t.n;
  auto C = [n](const I &x) { return Jet<T>(x, n); };
  Jet<T> zero_(0.0, n);
  if (sys == TWO || sys == TWOQ) {  // t = r; y = g, Delta, z, Gamma [, nu, Z, VZ, PiZ]
    const Jet<T> &g = y[0], &De = y[1], &z = y[2], &G = y[3];
    Jet<T> r2 = t * t, p = C(I(1)) - r2;
    Jet<T> Em = C(I(2) * M_) * p - C(KAP);
    Jet<T> gp = (C(M_) * g + C(A_ / I(2)) * De - G) / Em + C(A_ / I(2)) * (C(I(2)) * r2 - C(I(1))) / g + g / p;
    Jet<T> dg = zero_ - C(I(4)) * t * gp;
    Jet<T> dD = C(I(2)) * t * (z + Em) / g;
    Jet<T> core = G + C(A_ / I(2)) * De + (C(A_ / I(2)) * (C(I(2)) * r2 - C(I(1))) + g * g / p) * z / g;
    Jet<T> dz = dg * z / g + C(I(4)) * t * core / g;
    f[0] = dg; f[1] = dD; f[2] = dz; f[3] = zero_;
    if (sys == TWOQ) {
      const Jet<T> &nu = y[4];
      f[4] = nu * (C(I(1)) / t - C(I(2) * A_) * t * (C(I(2)) * r2 - C(I(1))) / (g * g) - C(I(2)) * dg / g);
      f[5] = nu;
      f[6] = nu * C(I(8)) * p * r2;
      f[7] = nu * g / p * (C(I(2) * M_) * p - C(KAP));
    }
  } else if (sys == ONE) {  // t = tau; y = Y, Gamma, qs
    const Jet<T> &Y = y[0], &G = y[1], &qs = y[2];
    Jet<T> g = G / C(M_) + qs * (C(I(1)) - t) * Y;
    f[0] = C(A_ / I(2)) * qs / g; f[1] = zero_; f[2] = zero_;
  } else {  // ONEQ: t = p; y = Y, Gamma, n, Z, VZ, PiZ
    const Jet<T> &Y = y[0], &G = y[1], &nn = y[2];
    Jet<T> q = C(I(2)) * t - C(I(1));
    Jet<T> g = G / C(M_) + q * Y;
    f[0] = zero_ - C(A_) / g; f[1] = zero_;
    f[2] = nn * (C(A_) * q / (g * g) - C(I(4)) * Y / g);
    f[3] = nn;
    f[4] = nn * C(I(8)) * t * (C(I(1)) - t);
    f[5] = nn * g * C(I(2) * (M_ - KAP));
  }
}

// value of f at one point
static void eval(Sys sys, const I &t, const std::vector<I> &y, std::vector<I> &f) {
  int d = dimOf(sys);
  std::vector<Jet<I>> Y(d), F(d);
  Jet<I> T(t, 1);
  for (int i = 0; i < d; i++) Y[i] = Jet<I>(y[i], 1);
  rhs<I>(sys, T, Y.data(), F.data());
  f.resize(d);
  for (int i = 0; i < d; i++) f[i] = F[i].c[0];
}

// Taylor coefficients 0..K of the solution through (t, y)
template <class T> std::vector<Jet<T>> taylor(Sys sys, const I &t, const std::vector<T> &y, int K) {
  int d = dimOf(sys);
  std::vector<Jet<T>> Y(d), F(d);
  for (int i = 0; i < d; i++) { Y[i].c[0] = y[i]; }
  for (int k = 0; k < K; k++) {
    Jet<T> tj(t, k + 1);
    tj.c[1] = T(1.0);
    for (int i = 0; i < d; i++) Y[i].n = k + 1;
    rhs<T>(sys, tj, Y.data(), F.data());
    for (int i = 0; i < d; i++) { Y[i].c[k + 1] = F[i].c[k] / T(double(k + 1)); }
  }
  for (int i = 0; i < d; i++) Y[i].n = K + 1;
  return Y;
}

// box containing all solutions that start in y at time t0 (a point), for times in [t0, t0+H] (H of any sign)
static std::vector<I> apriori(Sys sys, const I &T, const I &Hs, const std::vector<I> &y) {
  int d = dimOf(sys);
  std::vector<I> f, B(d);
  eval(sys, T, y, f);
  auto inflate = [](const I &x) {
    double r = 0.25 * (x.h - x.l) + 1e-14 * x.mag() + 1e-300;
    return I(dn(x.l - r), up(x.h + r));
  };
  for (int i = 0; i < d; i++) B[i] = inflate(y[i] + Hs * f[i]);
  for (int it = 0; it < 60; it++) {
    eval(sys, T, B, f);
    bool ok = true;
    std::vector<I> B1(d);
    for (int i = 0; i < d; i++) {
      B1[i] = y[i] + Hs * f[i];
      must(B1[i].finite(), "a priori box");
      ok = ok && B1[i].in(B[i]);
    }
    if (ok) return B1;
    for (int i = 0; i < d; i++) B[i] = inflate(B1[i]);
  }
  must(false, "no a priori box");
  return B;
}

// ------------------------------------------------------------------ affine forms in the parameter deviation
static std::array<I, 3> DTH;  // the box of dtheta = (dGamma, dDelta1, ds)
struct Aff {
  double c = 0;
  std::array<double, 3> S{{0, 0, 0}};
  I e;
  I spread() const { I r = e; for (int j = 0; j < 3; j++) r = r + I(S[j]) * DTH[j]; return r; }
  I range() const { return I(c) + spread(); }
};
// from an interval value c and interval derivative coefficients
static Aff make(const I &v, const std::array<I, 3> &J, const I &e) {
  Aff r;
  r.c = v.mid();
  r.e = e + (v - I(r.c));
  for (int j = 0; j < 3; j++) { r.S[j] = J[j].mid(); r.e = r.e + (J[j] - I(r.S[j])) * DTH[j]; }
  return r;
}
static Aff cst(const I &x) { return make(x, {I(0), I(0), I(0)}, I(0)); }
static Aff operator+(const Aff &a, const Aff &b) {
  return make(I(a.c) + I(b.c), {I(a.S[0]) + I(b.S[0]), I(a.S[1]) + I(b.S[1]), I(a.S[2]) + I(b.S[2])}, a.e + b.e);
}
static Aff operator-(const Aff &a, const Aff &b) {
  return make(I(a.c) - I(b.c), {I(a.S[0]) - I(b.S[0]), I(a.S[1]) - I(b.S[1]), I(a.S[2]) - I(b.S[2])}, a.e - b.e);
}
static Aff operator*(const Aff &a, const Aff &b) {
  std::array<I, 3> J;
  for (int j = 0; j < 3; j++) J[j] = I(a.c) * I(b.S[j]) + I(b.c) * I(a.S[j]);
  return make(I(a.c) * I(b.c), J, I(a.c) * b.e + I(b.c) * a.e + a.spread() * b.spread());
}

struct Piece { double t0, t1; std::vector<I> B; };

// one step of the Lohner method from the double t to the double t1
static void step(Sys sys, double t, double t1, std::vector<Aff> &y, std::vector<Piece> *rec) {
  int d = dimOf(sys);
  I H = I(t1) - I(t), T = hull(I(t), I(t1)), H01 = hull(I(0), H);
  std::vector<I> Y(d), c(d);
  for (int i = 0; i < d; i++) { c[i] = I(y[i].c); Y[i] = hull(y[i].range(), c[i]); }
  std::vector<I> B = apriori(sys, T, H01, Y);
  if (rec) rec->push_back({t, t1, B});
  auto pt = taylor<I>(sys, I(t), c, KMAX - 1);
  auto rem = taylor<I>(sys, T, B, KMAX);
  std::vector<std::vector<I>> J(d, std::vector<I>(d));
  for (int first = 0; first < d; first += ND) {
    std::vector<D> yd(d);
    for (int i = 0; i < d; i++) { yd[i] = D(Y[i]); if (i >= first && i < first + ND) yd[i].d[i - first] = I(1); }
    auto jt = taylor<D>(sys, I(t), yd, KMAX - 1);
    for (int i = 0; i < d; i++)
      for (int j = first; j < std::min(d, first + ND); j++) {
        I s = jt[i].c[KMAX - 1].d[j - first];
        for (int k = KMAX - 2; k >= 0; k--) s = s * H + jt[i].c[k].d[j - first];
        J[i][j] = s;
      }
  }
  I HK(1);
  for (int k = 0; k < KMAX; k++) HK = HK * H;
  std::vector<Aff> out(d);
  for (int i = 0; i < d; i++) {
    I v = pt[i].c[KMAX - 1];
    for (int k = KMAX - 2; k >= 0; k--) v = v * H + pt[i].c[k];
    v = v + rem[i].c[KMAX] * HK;
    std::array<I, 3> JS{I(0), I(0), I(0)};
    I e(0);
    for (int j = 0; j < d; j++) {
      for (int k = 0; k < 3; k++) JS[k] = JS[k] + J[i][j] * I(y[j].S[k]);
      e = e + J[i][j] * y[j].e;
    }
    out[i] = make(v, JS, e);
    must(out[i].range().finite(), "finite enclosure");
  }
  y = out;
}

static void integrate(Sys sys, double t, double t1, std::vector<Aff> &y, double hmax, double rel,
                      std::vector<Piece> *rec) {
  while (t != t1) {
    double H = hmax;
    if (rel > 0) H = std::min(H, t * rel);
    double nx = t < t1 ? std::min(t + H, t1) : std::max(t - H, t1);
    step(sys, t, nx, y, rec);
    t = nx;
  }
}

// ------------------------------------------------------------------ the end r = 0
// degree of the polynomial approximation; duals: d[0] = d/dGamma, d[1] = d/dDelta1
constexpr int NS = 5;
constexpr double R0 = 1.0 / 256;
typedef std::vector<D> Poly;
static Poly pm(const Poly &a, const Poly &b) {
  Poly r(a.size() + b.size() - 1, D(0.0));
  for (size_t i = 0; i < a.size(); i++)
    for (size_t j = 0; j < b.size(); j++) r[i + j] = r[i + j] + a[i] * b[j];
  return r;
}
static Poly pa(const Poly &a, const Poly &b) {
  Poly r(std::max(a.size(), b.size()), D(0.0));
  for (size_t i = 0; i < a.size(); i++) r[i] = r[i] + a[i];
  for (size_t i = 0; i < b.size(); i++) r[i] = r[i] + b[i];
  return r;
}
static Poly sc(const I &c, Poly a) { for (auto &x : a) x = D(c) * x; return a; }
static D cf(const Poly &p, int k) { return k >= 0 && k < (int)p.size() ? p[k] : D(0.0); }

struct Ser { Poly h, De, w; };
// residual polynomials of the system for (h, Delta, w) with g = r h, z = r h w
static void residuals(const Ser &s, const D &G, Poly &P1, Poly &P2, Poly &P3) {
  Poly Em{D(I(2) * M_ - KAP), D(0.0), D(I(-2) * M_)}, pp{D(1.0), D(0.0), D(-1.0)};
  Poly r{D(0.0), D(1.0)}, r2{D(0.0), D(0.0), D(1.0)};
  Poly rdh, rdw, dDe;
  for (size_t i = 0; i < s.h.size(); i++) rdh.push_back(D(double(i)) * s.h[i]);
  for (size_t i = 0; i < s.w.size(); i++) rdw.push_back(D(double(i)) * s.w[i]);
  for (size_t i = 1; i < s.De.size(); i++) dDe.push_back(D(double(i)) * s.De[i]);
  if (dDe.empty()) dDe.push_back(D(0.0));
  Poly pE = pm(pp, Em), h2 = pm(s.h, s.h), GD = pa(Poly{G}, sc(I(0) - A_ / I(2), s.De));
  // P1 = p Em h (r h' + h) - 2a(1-2r^2) p Em - 4 r (Gamma - a Delta/2) p h + 4 m r^2 h^2 p + 4 r^2 h^2 Em
  P1 = pm(pm(pE, s.h), pa(rdh, s.h));
  P1 = pa(P1, sc(I(-2) * A_, pm(pE, Poly{D(1.0), D(0.0), D(-2.0)})));
  P1 = pa(P1, sc(I(-4), pm(pm(r, GD), pm(pp, s.h))));
  P1 = pa(P1, sc(I(4) * M_, pm(r2, pm(h2, pp))));
  P1 = pa(P1, sc(I(4), pm(r2, pm(h2, Em))));
  // P2 = p (h^2 r w' - 4 Gamma - 2a Delta + 2a w) - 4 r^2 (a p + h^2) w
  Poly in = pa(pm(h2, rdw), Poly{D(-4.0) * G});
  in = pa(in, sc(I(-2) * A_, s.De));
  in = pa(in, sc(I(2) * A_, s.w));
  P2 = pa(pm(pp, in), sc(I(-4), pm(r2, pm(pa(sc(A_, pp), h2), s.w))));
  // P3 = h Delta' - 2 r w h - 2 Em
  P3 = pa(pm(s.h, dDe), sc(I(-2), pm(pm(r, s.w), s.h)));
  P3 = pa(P3, sc(I(-2), Em));
}
static Ser series(const D &G, const D &D0) {
  Ser s;
  s.h = {D(H0)};
  s.De = {D0};
  s.w = {(D(2.0) * G + D(A_) * D0) / D(A_)};
  Poly P1, P2, P3;
  for (int k = 1; k <= NS; k++) {
    // Delta_k from the coefficient of r^{k-1} of P3 = h Delta' - ...
    s.De.push_back(D(0.0));
    residuals(s, G, P1, P2, P3);
    s.De[k] = D(0.0) - cf(P3, k - 1) / D(H0 * I(double(k)));
    // the r^k coefficient of P1 is linear in h_k with factor p(0) Em(0) H0^2 (k+2)
    s.h.push_back(D(0.0));
    residuals(s, G, P1, P2, P3);
    D Em0(I(2) * M_ - KAP);
    s.h[k] = D(0.0) - cf(P1, k) / (Em0 * D(H0) * D(double(k + 2)));
    // the r^k coefficient of P2 is linear in w_k with factor H0^2 k + 2a = 2a (k+1)
    s.w.push_back(D(0.0));
    residuals(s, G, P1, P2, P3);
    s.w[k] = D(0.0) - cf(P2, k) / D(I(2) * A_ * I(double(k + 1)));
  }
  return s;
}
static D horner(const Poly &p, const I &r, size_t from = 0) {
  D v = p.back();
  for (int k = (int)p.size() - 2; k >= (int)from; k--) v = v * D(r) + p[k];
  return v;
}
struct Tube {
  Ser s;
  double eps[3];
};
// G, D0: intervals of the parameters.  Returns the polynomials and radii eps with
// |h - h_N| <= eps0 r^{NS+1}, |Delta - .| <= eps1 r^{NS+1}, |w - .| <= eps2 r^{NS+1} on [0,R0].
static Tube tube(const I &Gv, const I &D0v) {
  D G(Gv), D0(D0v);
  G.d[0] = I(1); D0.d[1] = I(1);
  Tube T;
  T.s = series(G, D0);
  Poly P1, P2, P3;
  residuals(T.s, G, P1, P2, P3);
  // the recursion must annihilate the low coefficients of the residuals (value and derivatives)
  auto vanishes = [](const Poly &P, int upto) {
    for (int k = 0; k <= upto; k++) {
      I x = cf(P, k).v;
      must(x.l <= 0 && x.h >= 0 && x.mag() * std::pow(R0, k) < 1e-8, "low residual coefficient does not vanish");
      for (int j = 0; j < 2; j++) {
        I y = cf(P, k).d[j];
        must(y.l <= 0 && y.h >= 0 && y.mag() * std::pow(R0, k) < 1e-8, "low residual derivative does not vanish");
      }
    }
  };
  vanishes(P1, NS);
  vanishes(P2, NS);
  vanishes(P3, NS - 1);
  I rr(0, R0);
  I hb = horner(T.s.h, rr).v, Db = horner(T.s.De, rr).v, wb = horner(T.s.w, rr).v;
  I Em = I(2) * M_ - KAP - I(2) * M_ * rr * rr, p = I(1) - rr * rr;
  auto tail = [&](const Poly &P, int lead) {
    I s(0);
    for (int k = (int)P.size() - 1; k >= lead; k--) s = s * I(R0) + I(P[k].v.mag());
    return s.h;
  };
  double R1 = (I(tail(P1, NS + 1)) / (p * Em * hb)).mag();
  double R3 = (I(tail(P3, NS)) / hb).mag();
  double R2 = (I(tail(P2, NS + 1)) / (p * hb * hb)).mag();
  I pw(1);
  for (int k = 0; k <= NS; k++) pw = pw * I(R0);
  double trial[3] = {1e3, 1e4, 1e5};
  for (int it = 0; it < 6; it++) {
    I H = hb + I(-trial[0], trial[0]) * pw, Dl = Db + I(-trial[1], trial[1]) * pw, W = wb + I(-trial[2], trial[2]) * pw;
    must(H.l > 0 && Em.l > 0, "positivity in the tube");
    I x = rr, x2 = rr * rr, core = G.v + A_ * Dl / I(2) - A_ * W / I(2);
    I H2 = H * H, H3 = H2 * H;
    double L11 = (I(1) - I(2) * A_ * (I(1) - I(2) * x2) / H2 - I(4) * M_ * x2 / Em - I(4) * x2 / p).mag();
    double L12 = (I(2) * A_ * x / Em).mag();
    double Lwh = (I(-8) * core / H3 - I(8) * x2 * A_ * W / H3).mag();
    double LwD = (I(2) * A_ / H2).mag();
    double Lww = (I(1) - I(2) * A_ / H2 + I(4) * x2 * (A_ / H2 + I(1) / p)).mag();
    double L31 = (I(2) * Em / H2).mag();
    double e[3] = {0, 0, 0};
    auto bound = [&](const double *q, double *o) {
      o[0] = ((I(R1) + I(L11) * I(q[0]) + I(L12) * I(q[1])) / I(NS + 3)).h;
      o[1] = (I(R3) / I(NS + 1) + I(L31) * I(q[0]) * I(R0) / I(NS + 2) + I(2) * I(q[2]) * I(R0) * I(R0) / I(NS + 3)).h;
      o[2] = ((I(R2) + I(Lwh) * I(q[0]) + I(LwD) * I(q[1]) + I(Lww) * I(q[2])) / I(NS + 2)).h;
    };
    for (int j = 0; j < 60; j++) { double o[3]; bound(e, o); std::copy(o, o + 3, e); }
    for (double &v : e) v = v * 1.01 + 1e-12;
    double o[3];
    bound(e, o);
    must(o[0] < e[0] && o[1] < e[1] && o[2] < e[2], "strict invariance of the tube");
    if (e[0] < trial[0] && e[1] < trial[1] && e[2] < trial[2]) {
      for (int i = 0; i < 3; i++) T.eps[i] = e[i];
      return T;
    }
    for (int i = 0; i < 3; i++) trial[i] = 2 * e[i];
  }
  must(false, "no tube");
  return T;
}

// ------------------------------------------------------------------ the map F
struct Run {
  std::array<Aff, 3> F;
  std::vector<Piece> recII, recI;
  std::vector<Aff> endII;
  Tube T;
};

// theta = centre + DTH
static Run run(const std::array<double, 3> &th, bool record) {
  Run R;
  I Gv = I(th[0]) + DTH[0], D0v = I(th[1]) + DTH[1];
  R.T = tube(Gv, D0v);
  // state at r = R0 as affine forms (the polynomial part with its derivative, the tube as error)
  Tube tc = tube(I(th[0]), I(th[1]));
  I pw(1);
  for (int k = 0; k <= NS; k++) pw = pw * I(R0);
  auto at = [&](const Poly &pc, const Poly &pbox, double eps) {
    D c = horner(pc, I(R0)), b = horner(pbox, I(R0));
    I rad = I(-eps, eps) * pw;
    return make(c.v, {b.d[0], b.d[1], I(0)}, rad);
  };
  Aff h = at(tc.s.h, R.T.s.h, R.T.eps[0]), De = at(tc.s.De, R.T.s.De, R.T.eps[1]), w = at(tc.s.w, R.T.s.w, R.T.eps[2]);
  Aff G = make(I(th[0]), {I(1), I(0), I(0)}, I(0));
  Aff g = cst(I(R0)) * h;
  std::vector<Aff> y{g, De, g * w, G};
  double sc_ = th[2];
  integrate(TWO, R0, sc_, y, 1.0 / 256, 1.0 / 16, record ? &R.recII : nullptr);
  // s = sc + ds:  y(s) = y(sc) + f(box) ds
  std::vector<I> Y(4), f;
  for (int i = 0; i < 4; i++) Y[i] = y[i].range();
  I T = I(sc_) + DTH[2];
  std::vector<I> B = apriori(TWO, T, DTH[2], Y);
  eval(TWO, T, B, f);
  if (record) R.recII.push_back({T.l, T.h, B});  // T is rounded outwards
  for (int i = 0; i < 4; i++) {
    y[i].S[2] = f[i].mid();
    y[i].e = y[i].e + (f[i] - I(y[i].S[2])) * DTH[2];
  }
  R.endII = y;
  Aff s = make(I(sc_), {I(0), I(0), I(1)}, I(0));
  Aff one = cst(I(1)), two = cst(I(2));
  Aff Yv = cst(A_ / (I(2) * (M_ - KAP))) * y[1];
  Aff qs = one - two * s * s;
  R.F[0] = cst(I(2) * M_) * s * s - cst(KAP) - y[2];
  R.F[1] = y[0] - cst(I(1) / M_) * G - qs * Yv;
  std::vector<Aff> z{Yv, G, qs};
  integrate(ONE, 0.0, 1.0, z, 1.0 / 32, 0, record ? &R.recI : nullptr);
  R.F[2] = z[0];
  return R;
}

static bool inv3(double M[3][3], double C[3][3]) {
  double det = M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) +
               M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
  if (det == 0) return false;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      C[j][i] = (M[(i + 1) % 3][(j + 1) % 3] * M[(i + 2) % 3][(j + 2) % 3] -
                 M[(i + 1) % 3][(j + 2) % 3] * M[(i + 2) % 3][(j + 1) % 3]) / det;
  return true;
}

int main(int argc, char **argv) {
  must(argc == 6, "usage: cert_b KN KD Gamma0 Delta0 pstar0");
  int kn = std::atoi(argv[1]), kd = std::atoi(argv[2]);
  A_ = I(0.25);
  M_ = isqrt(I(2));
  KAP = isqrt(I(kn) / I(kd));
  H0 = isqrt(I(2) * A_);
  std::array<double, 3> th{std::atof(argv[3]), std::atof(argv[4]), std::sqrt(1 - std::atof(argv[5]))};
  std::printf("kappa^2 = %d/%d, a = 1/4, m = sqrt 2; binary64 intervals, outward by one ulp per operation\n", kn, kd);
  double C[3][3];
  // non-rigorous Newton iteration on the midpoints
  for (int it = 0; it < 6; it++) {
    for (auto &d : DTH) d = I(-1e-11, 1e-11);
    Run R = run(th, false);
    double M[3][3];
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) M[i][j] = R.F[i].S[j];
    must(inv3(M, C), "singular Jacobian");
    double dx[3], size = 0;
    for (int i = 0; i < 3; i++) {
      dx[i] = 0;
      for (int j = 0; j < 3; j++) dx[i] += C[i][j] * R.F[j].c;
      size = std::max(size, std::fabs(dx[i]));
    }
    for (int i = 0; i < 3; i++) th[i] -= dx[i];
    std::printf("newton %d: step %.2e\n", it, size);
    if (size < 1e-12) break;
  }
  {
    I c[3][3];
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) c[i][j] = I(C[i][j]);
    I det = c[0][0] * (c[1][1] * c[2][2] - c[1][2] * c[2][1]) - c[0][1] * (c[1][0] * c[2][2] - c[1][2] * c[2][0]) +
            c[0][2] * (c[1][0] * c[2][1] - c[1][1] * c[2][0]);
    std::printf("det C in [%.6e, %.6e]\n", det.l, det.h);
    must(det.l > 0 || det.h < 0, "preconditioner not proved nonsingular");
  }
  // Poincare-Miranda on the box theta + [-delta,delta]^3 for G = C F
  const double delta = 1e-9;
  for (auto &d : DTH) d = I(-delta, delta);
  Run R = run(th, true);
  std::printf("centre: Gamma %.17g  Delta1 %.17g  s %.17g\n", th[0], th[1], th[2]);
  for (int i = 0; i < 3; i++) {
    Aff s = cst(I(0));
    for (int j = 0; j < 3; j++) s = s + cst(I(C[i][j])) * R.F[j];
    I rest = I(s.c) + s.e;
    for (int j = 0; j < 3; j++) if (j != i) rest = rest + I(s.S[j]) * DTH[j];
    I plus = rest + I(s.S[i]) * I(delta), minus = rest - I(s.S[i]) * I(delta);
    std::printf("  face %d: (CF)_%d in [%+.6e, %+.6e] at +delta, [%+.6e, %+.6e] at -delta\n", i + 1, i + 1,
                plus.l, plus.h, minus.l, minus.h);
    must(plus.l > 0 && minus.h < 0, "Miranda sign condition");
  }
  std::printf("POINCARE-MIRANDA: all six face conditions hold => a zero of F within %g of the centre\n", delta);
  I G = I(th[0]) + DTH[0], D0 = I(th[1]) + DTH[1], s = I(th[2]) + DTH[2];
  I pstar = I(1) - s * s;
  std::printf("Gamma  in [%.12f, %.12f]\nDelta1 in [%.12f, %.12f]\np*     in [%.12f, %.12f]\n", G.l, G.h, D0.l, D0.h,
              pstar.l, pstar.h);
  std::printf("tube at r = 0: degree %d, r0 = 1/256, eps = %.3g %.3g %.3g\n", NS, R.T.eps[0], R.T.eps[1], R.T.eps[2]);

  // ---------------- sign conditions
  double minh = 1e9, maxS = -1e9, minS2 = 1e9, max2 = -1e9, ming = 1e9;
  {
    I pw(1);
    for (int k = 0; k <= NS; k++) pw = pw * I(R0);
    I rr(0, R0);
    I h = horner(R.T.s.h, rr).v + I(-R.T.eps[0], R.T.eps[0]) * pw;
    I w = horner(R.T.s.w, rr).v + I(-R.T.eps[2], R.T.eps[2]) * pw;
    I S = I(2) * M_ * rr * rr - KAP - rr * h * w;
    must(h.l > 0 && S.h < 0 && (S + I(2) * KAP).l > 0, "signs on [0,r0]");
  }
  double r1 = th[2] - 1.0 / 16;
  double covered = R0;
  for (const Piece &P : R.recII) {
    I r = hull(I(P.t0), I(P.t1));
    const I &g = P.B[0], &z = P.B[2];
    I S = I(2) * M_ * r * r - KAP - z;
    must(g.l > 0, "g > 0 (II)");
    must((S + I(2) * KAP).l > 0, "S + 2 kappa > 0");
    minh = std::min(minh, (g / r).l);
    minS2 = std::min(minS2, (S + I(2) * KAP).l);
    if (P.t1 > r1) {  // S'' = 4m - z'' along the solution
      std::vector<I> f;
      eval(TWO, r, P.B, f);
      Jet<I> t(r, 2), yj[4], fj[4];
      t.c[1] = I(1);
      for (int i = 0; i < 4; i++) { yj[i] = Jet<I>(P.B[i], 2); yj[i].c[1] = f[i]; }
      rhs<I>(TWO, t, yj, fj);
      I S2 = I(4) * M_ - fj[2].c[1];
      must(S2.h < 0, "S'' < 0 near s");
      max2 = std::max(max2, S2.h);
    }
    if (P.t0 < r1) {
      must(S.h < 0, "S < 0 below r1");
      maxS = std::max(maxS, S.h);
    }
    must(P.t0 <= covered, "no gap");
    covered = std::max(covered, P.t1);
  }
  must(covered >= s.h, "coverage up to s");
  for (const Piece &P : R.recI) {
    I tau = hull(I(P.t0), I(P.t1));
    I g = P.B[1] / M_ + P.B[2] * (I(1) - tau) * P.B[0];
    must(g.l > 0, "g > 0 (I)");
    ming = std::min(ming, g.l);
  }
  must(G.l > 0 && pstar.l > 0.5 && pstar.h < 1, "range of the unknowns");
  std::printf("II: %zu pieces, h >= %.6f, S <= %.6f below %.6f, S'' <= %.6f above, S+2kappa >= %.6f\n",
              R.recII.size(), minh, maxS, r1, max2, minS2);
  std::printf("I : %zu pieces, g >= %.6f\nALL SIGN CONDITIONS VERIFIED\n", R.recI.size(), ming);

  // ---------------- invariant law
  {
    // start at rq = 2^-20 (the tube holds on [0,R0], hence there);
    // nu(r) = 2 exp(Psi(r))/h(r)^2, Psi = int_0^r ((2a-h^2)/(r h^2) - 4ar/h^2)
    const double rq = std::ldexp(1.0, -20);
    I pw(1);
    for (int k = 0; k <= NS; k++) pw = pw * I(rq);
    I rr(0, rq);
    I herr = I(-R.T.eps[0], R.T.eps[0]);
    I hb = horner(R.T.s.h, rr).v + herr * pw;
    I quo = horner(R.T.s.h, rr, 1).v + herr * pw / I(rq);
    I dPsi = (I(0) - quo) * (hb + H0) / (hb * hb) - I(4) * A_ * rr / (hb * hb);
    I h0v = horner(R.T.s.h, I(rq)).v + herr * pw;
    I nu1 = I(2) * iexp_small(I(rq) * dPsi) / (h0v * h0v);
    I nur = I(2) * iexp_small(rr * dPsi) / (hb * hb);
    I Z0 = I(rq) * nur;
    I V0 = Z0 * I(8) * (I(1) - rr * rr) * rr * rr;
    I P0 = Z0 * rr * hb * (I(2) * M_ * (I(1) - rr * rr) - KAP) / (I(1) - rr * rr);
    // interval (not affine) initial data: affine forms with all dependence in the error term
    Aff G = make(I(th[0]), {I(1), I(0), I(0)}, I(0));
    {  // keep the parameter dependence of the polynomial part
      Tube tc = tube(I(th[0]), I(th[1]));
      auto at = [&](const Poly &pc, const Poly &pbox, double eps) {
        D c = horner(pc, I(rq)), b = horner(pbox, I(rq));
        return make(c.v, {b.d[0], b.d[1], I(0)}, I(-eps, eps) * pw);
      };
      Aff ha = at(tc.s.h, R.T.s.h, R.T.eps[0]), Da = at(tc.s.De, R.T.s.De, R.T.eps[1]), wa = at(tc.s.w, R.T.s.w, R.T.eps[2]);
      Aff g = cst(I(rq)) * ha;
      std::vector<Aff> y{g, Da, g * wa, G, cst(nu1), cst(Z0), cst(V0), cst(P0)};
      integrate(TWOQ, rq, th[2], y, 1.0 / 256, 1.0 / 16, nullptr);
      std::vector<I> Y(8), f;
      for (int i = 0; i < 8; i++) Y[i] = y[i].range();
      I T = I(th[2]) + DTH[2];
      std::vector<I> B = apriori(TWOQ, T, DTH[2], Y);
      eval(TWOQ, T, B, f);
      for (int i = 0; i < 8; i++) Y[i] = Y[i] + f[i] * DTH[2];
      I nuII = Y[4], ZII = Y[5], VII = Y[6], PII = Y[7];
      std::vector<Aff> z{cst(I(0)), G, cst(I(1)), cst(I(0)), cst(I(0)), cst(I(0))};
      I pl = I(1) - I(th[2]) * I(th[2]);
      double pc = pl.mid();
      integrate(ONEQ, 0.5, pc, z, 1.0 / 128, 0, nullptr);
      std::vector<I> Yz(6);
      for (int i = 0; i < 6; i++) Yz[i] = z[i].range();
      I dp = pstar - I(pc);
      std::vector<I> B2 = apriori(ONEQ, hull(pstar, I(pc)), hull(I(0), dp), Yz);
      eval(ONEQ, hull(pstar, I(pc)), B2, f);
      for (int i = 0; i < 6; i++) Yz[i] = Yz[i] + dp * f[i];
      I nI = Yz[2], ZI = Yz[3], VI = Yz[4], PI = Yz[5];
      I lam = nI * I(2) * s / nuII;
      I Z = ZI + lam * ZII, V = (VI + lam * VII) / Z, Pi = (PI + lam * PII) / Z;
      std::printf("error variance V in [%.9f, %.9f]\n", V.l, V.h);
      std::printf("surplus from the invariant law in [%.9f, %.9f]\n", Pi.l, Pi.h);
      must(Pi.l <= G.range().h && G.range().l <= Pi.h, "surplus from the law equals Gamma");
    }
  }
  return 0;
}
