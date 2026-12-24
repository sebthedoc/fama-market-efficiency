/* Exact Bayes filter on a lattice for a memoryless rule x_t = phi(e_t), e = mu - p.
   Discrete-time model (step h), exact in its own right:
     dQ = phi(mu - p) h + sz sqrt(h) zeta,   mu' = mu e^{-a h} + s xi,   p = E[mu | Q].
   phi is odd and given by a table on [0, emax] with step de (linear interpolation).
   The posterior is kept on an active window [lo, hi] of the lattice (relative cut tol).
   Per block the following sums are stored (NS columns):
     0 c            1 c^2          2 v=E[e^2|Q]   3 R=E[|x| |Q]   4 R^2
     5 w=x e-kap|x| 6 xhat^2       7 x^2          8 (x-xhat)^2    9 1{|e|>kap}
    10 e^2         11 c*R         12 E[x g(e)|Q] (g at kap)      13 c*E[x g|Q]
    14 P(|e|>kap|Q) 15 c^2 * P(|e|>kap|Q)  16 E[e g(e)|Q]  17 count
   The true error is stored every `stride` steps in epath.
   hist: nbin bins of the true error on [-ehmax, ehmax], 6 sums per bin:
     count, c, c^2, c*xhat, xhat, x  (conditional impact moments given e). */
#include <math.h>
#include <string.h>

#define NS 18

static inline double phi_tab(double e, const double *tab, int nt, double de)
{
    double ae = fabs(e), u = ae / de; int i = (int)u; double v;
    if (i >= nt - 1) v = tab[nt - 1]; else { double f = u - i; v = tab[i] * (1 - f) + tab[i + 1] * f; }
    return e >= 0 ? v : -v;
}

void advance(int n, int hb, const double *Kb, const double *grid,
             const double *tab, int nt, double de,
             double sz, double kappa, double h, double decay, double s,
             double *pi, int *win, double *mu_io,
             long nsteps, long nburn, long per, int nblk,
             const double *xi, const double *ze,
             double *acc, long stride, double *epath, double *work, double tol,
             double *hist, int nbin, double ehmax)
{
    double mu = *mu_io, sq = sz * sqrt(h), isz2 = 1.0 / (sz * sz);
    double *ph = work, *out = work + n; int lo = win[0], hi = win[1];
    int wdt = 2 * hb + 1; long ne = 0;
    for (long k = 0; k < nsteps; k++) {
        double p = 0; for (int i = lo; i <= hi; i++) p += pi[i] * grid[i];
        double xhat = 0, c = 0, R = 0, v = 0, G = 0, P = 0, EG = 0;
        for (int i = lo; i <= hi; i++) {
            double eg = grid[i] - p, ae = fabs(eg), phv = phi_tab(eg, tab, nt, de);
            ph[i] = phv;
            double pp = pi[i] * phv;
            xhat += pp; c += pp * eg; R += fabs(pp); v += pi[i] * eg * eg;
            if (ae > kappa) { double g = eg > 0 ? eg - kappa : eg + kappa; G += pp * g; P += pi[i]; EG += pi[i] * eg * g; }
        }
        double e = mu - p, x = phi_tab(e, tab, nt, de);
        if (k >= nburn) {
            long ib = (k - nburn) / per;
            if (ib < nblk) {
                double *A = acc + ib * NS;
                A[0] += c; A[1] += c * c; A[2] += v; A[3] += R; A[4] += R * R;
                A[5] += x * e - kappa * fabs(x); A[6] += xhat * xhat; A[7] += x * x;
                A[8] += (x - xhat) * (x - xhat); A[9] += fabs(e) > kappa ? 1.0 : 0.0;
                A[10] += e * e; A[11] += c * R; A[12] += G; A[13] += c * G;
                A[14] += P; A[15] += c * c * P; A[16] += EG; A[17] += 1.0;
            }
            if (stride > 0 && (k - nburn) % stride == 0) epath[ne++] = e;
            if (nbin > 0) {
                double u = (e + ehmax) / (2 * ehmax) * nbin;
                if (u >= 0 && u < nbin) {
                    double *Hh = hist + 6 * (int)u;
                    Hh[0] += 1.0; Hh[1] += c; Hh[2] += c * c; Hh[3] += c * xhat; Hh[4] += xhat; Hh[5] += x;
                }
            }
        }
        double dQ = x * h + sq * ze[k], a1 = dQ * isz2, a2 = 0.5 * h * isz2, mx = -1e300;
        for (int i = lo; i <= hi; i++) { double lw = ph[i] * a1 - ph[i] * ph[i] * a2; ph[i] = lw; if (lw > mx) mx = lw; }
        for (int i = lo; i <= hi; i++) ph[i] = pi[i] * exp(ph[i] - mx);
        int olo = lo - hb < 0 ? 0 : lo - hb, ohi = hi + hb >= n ? n - 1 : hi + hb;
        memset(out + olo, 0, sizeof(double) * (ohi - olo + 1));
        for (int j = lo; j <= hi; j++) {
            double pj = ph[j]; if (pj == 0.0) continue;
            int l2 = j - hb < 0 ? 0 : j - hb, h2 = j + hb >= n ? n - 1 : j + hb;
            const double *Kj = Kb + (long)j * wdt + (l2 - j + hb);
            double *o = out + l2; int len = h2 - l2 + 1;
            for (int t = 0; t < len; t++) o[t] += Kj[t] * pj;
        }
        double tot = 0, om = 0;
        for (int i = olo; i <= ohi; i++) { tot += out[i]; if (out[i] > om) om = out[i]; }
        double cut = tol * om;
        while (olo < ohi && out[olo] < cut) olo++;
        while (ohi > olo && out[ohi] < cut) ohi--;
        tot = 0; for (int i = olo; i <= ohi; i++) tot += out[i];
        double it = 1.0 / tot;
        for (int i = lo; i <= hi; i++) pi[i] = 0.0;
        for (int i = olo; i <= ohi; i++) pi[i] = out[i] * it;
        lo = olo; hi = ohi;
        mu = mu * decay + s * xi[k];
    }
    win[0] = lo; win[1] = hi; *mu_io = mu;
}
