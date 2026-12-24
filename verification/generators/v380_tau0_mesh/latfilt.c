/* Exact Bayes filter on a lattice for the discrete-time closed loop
   dQ = phi(mu - p) h + sz sqrt(h) zeta,  mu' = mu e^{-a h} + s xi,  p = E[mu | Q],
   phi(e) = M sign(e) (|e| - L)_+ .  Several step multiples r share one fine path.
   State is kept by the caller; advance() processes nbig big steps (rmax fine steps each). */
#include <math.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int n, nsub, rmax, nblk;
    long nb, per;           /* burn-in big steps, big steps per block */
    double L, M, sz, kappa, dt, decay, s;
} par_t;

/* Kb[r]: banded kernel, row-major by column j: Kb[j*(2*hb+1) + (i-j+hb)] */
void advance(const par_t *P, const int *sub, const int *hb, double **Kb, const double *grid,
             double **pis, double *mu_io, double *mu0, double *dB,
             long big0, long nbig, const double *xi, const double *ze,
             double *acc /* nsub*nblk*6 */, double *cnt /* nsub*nblk */, double *work)
{
    int n = P->n; double mu = *mu_io; long k = 0;
    double sq = P->sz * sqrt(P->dt), isz2 = 1.0 / (P->sz * P->sz);
    double *ph = work, *out = work + n;
    for (long big = big0; big < big0 + nbig; big++) {
        long ib = (big >= P->nb) ? (big - P->nb) / P->per : -1;
        for (int f = 0; f < P->rmax; f++) {
            for (int q = 0; q < P->nsub; q++) if (f % sub[q] == 0) { mu0[q] = mu; dB[q] = 0.0; }
            double z = sq * ze[k], munew = mu * P->decay + P->s * xi[k]; k++;
            for (int q = 0; q < P->nsub; q++) {
                int r = sub[q]; dB[q] += z;
                if ((f + 1) % r) continue;
                double *pi = pis[q]; double h = r * P->dt;
                double p = 0; for (int i = 0; i < n; i++) p += pi[i] * grid[i];
                double xhat = 0, c = 0, absx = 0, v = 0;
                for (int i = 0; i < n; i++) {
                    double eg = grid[i] - p, ae = fabs(eg);
                    double m = ae > P->L ? P->M * (ae - P->L) : 0.0;
                    double phv = eg >= 0 ? m : -m;
                    ph[i] = phv;
                    double pp = pi[i] * phv;
                    xhat += pp; c += pp * eg; absx += fabs(pp); v += pi[i] * eg * eg;
                }
                double e = mu0[q] - p, ae = fabs(e);
                double xm = ae > P->L ? P->M * (ae - P->L) : 0.0, x = e >= 0 ? xm : -xm;
                if (ib >= 0 && ib < P->nblk) {
                    double *A = acc + ((long)q * P->nblk + ib) * 6;
                    A[0] += c; A[1] += c * c; A[2] += v; A[3] += absx;
                    A[4] += x * e - P->kappa * fabs(x); A[5] += xhat * xhat;
                    cnt[(long)q * P->nblk + ib] += 1.0;
                }
                double dQ = x * h + dB[q], a1 = dQ * isz2, a2 = 0.5 * h * isz2, mx = -1e300;
                for (int i = 0; i < n; i++) { double lw = ph[i] * a1 - ph[i] * ph[i] * a2; ph[i] = lw; if (lw > mx) mx = lw; }
                for (int i = 0; i < n; i++) ph[i] = pi[i] * exp(ph[i] - mx);
                int H = hb[q], wdt = 2 * H + 1; const double *K = Kb[q];
                memset(out, 0, sizeof(double) * n);
                for (int j = 0; j < n; j++) {
                    double pj = ph[j]; if (pj == 0.0) continue;
                    int lo = j - H < 0 ? 0 : j - H, hi = j + H >= n ? n - 1 : j + H;
                    const double *Kj = K + (long)j * wdt + (lo - j + H);
                    double *o = out + lo; int len = hi - lo + 1;
                    for (int t = 0; t < len; t++) o[t] += Kj[t] * pj;
                }
                double tot = 0; for (int i = 0; i < n; i++) tot += out[i];
                double it = 1.0 / tot; for (int i = 0; i < n; i++) pi[i] = out[i] * it;
            }
            mu = munew;
        }
    }
    *mu_io = mu;
}
