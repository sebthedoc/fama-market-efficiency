/* Same exact Bayes filter as latfilt.c, on a window of the lattice dx*Z that follows the
   posterior mean.  The window is [o-nw, o+nw] in lattice units; it is moved by whole cells,
   so lattice points are never interpolated.  Cells whose mass is below TRIM times the
   maximum at either end of the support are dropped. */
#include <math.h>
#include <string.h>
#include <Accelerate/Accelerate.h>
#define TRIM 1e-24
#define NMAX 4096

typedef struct {
    int n, nsub, rmax, nblk;          /* n = 2*nw+1 */
    long nb, per;
    double L, M, sz, kappa, dt, decay, s, dx;
    int na;                           /* kernel table covers absolute indices -na..na */
} par_t;
typedef struct { int o, lo, hi; } win_t;

/* Kb[q]: column (absolute index J+na) * (2*hb+1) + (i-j+hb) */
void advance(const par_t *P, const int *sub, const int *hb, double **Kb,
             double **pis, win_t *w, double *mu_io, double *mu0, double *dB,
             long big0, long nbig, const double *xi, const double *ze,
             double *acc, double *cnt)
{
    int n = P->n, nw = P->n / 2; double mu = *mu_io; long k = 0, dx_i = 0;
    double sq = P->sz * sqrt(P->dt), isz2 = 1.0 / (P->sz * P->sz), dx = P->dx;
    static _Thread_local double ph[NMAX], lw[NMAX], ex[NMAX], out[NMAX + 1024], g[NMAX];
    for (long big = big0; big < big0 + nbig; big++) {
        long ib = (big >= P->nb) ? (big - P->nb) / P->per : -1;
        for (int f = 0; f < P->rmax; f++) {
            for (int q = 0; q < P->nsub; q++) if (f % sub[q] == 0) { mu0[q] = mu; dB[q] = 0.0; }
            double z = sq * ze[k], munew = mu * P->decay + P->s * xi[k]; k++;
            for (int q = 0; q < P->nsub; q++) {
                int r = sub[q]; dB[q] += z;
                if ((f + 1) % r) continue;
                double *pi = pis[q]; double h = r * P->dt; win_t *W = &w[q];
                int lo = W->lo, hi = W->hi, len = hi - lo;
                double x0 = (W->o - nw) * dx;
                double p = 0; for (int i = lo; i < hi; i++) { g[i] = x0 + i * dx; p += pi[i] * g[i]; }
                double xhat = 0, c = 0, absx = 0, v = 0;
                for (int i = lo; i < hi; i++) {
                    double eg = g[i] - p, ae = fabs(eg) - P->L;
                    double m = P->M * (ae > 0 ? ae : 0.0);
                    double phv = copysign(m, eg);
                    ph[i] = phv;
                    double pp = pi[i] * phv;
                    xhat += pp; c += pp * eg; absx += fabs(pp); v += pi[i] * eg * eg;
                }
                double e = mu0[q] - p, ae = fabs(e) - P->L;
                double x = copysign(P->M * (ae > 0 ? ae : 0.0), e);
                if (ib >= 0 && ib < P->nblk) {
                    double *A = acc + ((long)q * P->nblk + ib) * 6;
                    A[0] += c; A[1] += c * c; A[2] += v; A[3] += absx;
                    A[4] += x * e - P->kappa * fabs(x); A[5] += xhat * xhat;
                    cnt[(long)q * P->nblk + ib] += 1.0;
                }
                double dQ = x * h + dB[q], a1 = dQ * isz2, a2 = 0.5 * h * isz2;
                for (int i = lo; i < hi; i++) lw[i] = ph[i] * (a1 - ph[i] * a2);
                double mx; vDSP_maxvD(lw + lo, 1, &mx, len);
                for (int i = lo; i < hi; i++) lw[i] -= mx;
                vvexp(ex + lo, lw + lo, &len);
                for (int i = lo; i < hi; i++) ex[i] *= pi[i];
                int H = hb[q], wdt = 2 * H + 1;
                double *o = out + 512;            /* o[i] for i in [lo-H, hi+H) */
                memset(o + lo - H, 0, sizeof(double) * (len + 2 * H));
                const double *K = Kb[q] + (long)(W->o - nw + P->na) * wdt;
                for (int j = lo; j < hi; j++) {
                    double pj = ex[j]; const double *Kj = K + (long)j * wdt; double *oo = o + j - H;
                    for (int t = 0; t < wdt; t++) oo[t] += Kj[t] * pj;
                }
                int nlo = lo - H < 0 ? 0 : lo - H, nhi = hi + H > n ? n : hi + H;
                double top; vDSP_maxvD(o + nlo, 1, &top, nhi - nlo);
                double cut = top * TRIM;
                while (o[nlo] < cut) nlo++;
                while (o[nhi - 1] < cut) nhi--;
                double tot = 0; for (int i = nlo; i < nhi; i++) tot += o[i];
                double it = 1.0 / tot;
                memset(pi + lo, 0, sizeof(double) * len);
                for (int i = nlo; i < nhi; i++) pi[i] = o[i] * it;
                /* recentre by whole cells */
                int d = (int)lround(p / dx) - W->o;
                if (d > 16 || d < -16) {
                    if (nlo - d < 0) d = nlo;
                    if (nhi - d > n) d = nhi - n;
                    memmove(pi + nlo - d, pi + nlo, sizeof(double) * (nhi - nlo));
                    if (d > 0) memset(pi + (nhi - d > nlo ? nhi - d : nlo), 0, sizeof(double) * (nhi - (nhi - d > nlo ? nhi - d : nlo)));
                    else memset(pi + nlo, 0, sizeof(double) * ((-d < nhi - nlo) ? -d : nhi - nlo));
                    W->o += d; nlo -= d; nhi -= d;
                }
                W->lo = nlo; W->hi = nhi;
            }
            mu = munew;
        }
    }
    *mu_io = mu;
}
