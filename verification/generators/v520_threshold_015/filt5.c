/* Pseudo-spectral (Fourier) solution of the public filter in e = mu - p, one thread.
 *
 * q = posterior density of e on a periodic grid e_j = -H + j*de, j<NN.  One time step dt:
 *   1. q  *= exp((h-hbar) dI - (h-hbar)^2 dt/2),  dI = dY - hbar dt,  dY = x dt + dB (Bayes)
 *   2. m   = posterior mean of e
 *   3. OU transition and re-centring by m: Gaussian kernel and shift applied to the Fourier
 *      coefficients, the OU contraction e->rho e through the spectral derivative.
 * The simulated trader has the true e; x = rule(e_true). Both routes to the surplus
 * come from the same path: identity (c - kappa E|x|, public) and realised (x e - kappa|x|).
 * The rule's kinks are projected on the grid with an Euler-Maclaurin correction, so that
 * node sums reproduce integrals of rule*smooth.
 * Several step sizes (integer multiples of the base step d) run on the same noise.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

#ifndef NN
#define NN 128
#endif
#define W 8
#define HW (W/2)
#define MAXLEV 6
typedef float v4 __attribute__((ext_vector_type(4)));
typedef float v8 __attribute__((ext_vector_type(8)));
typedef int i8 __attribute__((ext_vector_type(8)));

/* ---------- RNG: xoshiro256++ and ziggurat ---------- */
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(rng_t*r){
  uint64_t *s=r->s, res=rotl(s[0]+s[3],23)+s[0], t=s[1]<<17;
  s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=rotl(s[3],45); return res;}
static void seed_rng(rng_t*r,uint64_t seed){
  for(int i=0;i<4;i++){seed+=0x9e3779b97f4a7c15ULL; uint64_t z=seed;
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; r->s[i]=z^(z>>31);} }
static inline double unif(rng_t*r){return ((nxt(r)>>11)+0.5)*(1.0/9007199254740992.0);}
static double zx[257], zf[257];
static void zig_init(void){
  double R=3.6541528853610088, V=0.00492867323399;
  zx[0]=V/exp(-0.5*R*R); zx[1]=R;
  for(int i=2;i<256;i++) zx[i]=sqrt(-2*log(V/zx[i-1]+exp(-0.5*zx[i-1]*zx[i-1])));
  zx[256]=0; for(int i=0;i<=256;i++) zf[i]=exp(-0.5*zx[i]*zx[i]); }
static inline double gauss(rng_t*r){
  for(;;){ uint64_t u=nxt(r); int i=u&255; double s=(u&256)?-1.0:1.0;
    double x=((u>>11))*(1.0/9007199254740992.0)*zx[i];
    if(x<zx[i+1]) return s*x;
    if(i==0){ double a,b; do{a=-log(unif(r))/zx[1]; b=-log(unif(r));}while(b+b<a*a); return s*(zx[1]+a);}
    if(zf[i]+unif(r)*(zf[i+1]-zf[i]) < exp(-0.5*x*x)) return s*x; } }

/* ---------- FFT (Stockham, radix 2), one transform per SIMD lane ---------- */
static float twr[NN], twi[NN];
#define FFT_BODY(NAME,V) \
static void NAME(V *restrict xr, V *restrict xi, V *restrict yr, V *restrict yi, float sign, V **outr, V **outi){ \
  int l=NN/2, m=1; \
  while(l>=1){ \
    for(int j=0;j<l;j++){ \
      float wr=twr[j*m], wi=sign*twi[j*m]; \
      const V *ar=xr+j*m, *ai=xi+j*m, *br=xr+j*m+NN/2, *bi=xi+j*m+NN/2; \
      V *cr=yr+2*j*m, *ci=yi+2*j*m, *dr=yr+2*j*m+m, *di=yi+2*j*m+m; \
      for(int k=0;k<m;k++){ \
        V tr=ar[k]-br[k], ti=ai[k]-bi[k]; \
        cr[k]=ar[k]+br[k]; ci[k]=ai[k]+bi[k]; \
        dr[k]=tr*wr-ti*wi; di[k]=tr*wi+ti*wr; } } \
    V *t=xr; xr=yr; yr=t; t=xi; xi=yi; yi=t; \
    l>>=1; m<<=1; } \
  *outr=xr; *outi=xi; }
FFT_BODY(fft4,v4)
FFT_BODY(fft8,v8)

#define SEL(c,a,b) __builtin_elementwise_abs(a)  /* unused */
#undef SEL
static inline v8 vsel(i8 c, v8 a, v8 b){ return (v8)((c&(i8)a)|(~c&(i8)b)); }
static inline v8 vfexp(v8 x){
  x = vsel(x< -80.f, (v8)-80.f, x); x = vsel(x>60.f,(v8)60.f,x);
  v8 fx = x*1.44269504088896341f;
  v8 n = __builtin_elementwise_floor(fx+0.5f);
  v8 r = x - n*0.693359375f - n*(-2.12194440e-4f);
  v8 p = 1.f+r*(1.f+r*(0.5f+r*(0.16666667f+r*(0.04166667f+r*(0.0083333310f+r*0.0013888889f)))));
  i8 u=(__builtin_convertvector(n,i8)+127)<<23; return p*(v8)u; }

/* ---------- parameters ---------- */
static double a,kk,kappa,M0,L0,gam,del,vb,H,d;
static double de, Ecut=4.0;
static float mask[NN];
static double filt_a=16, filt_p=12;
static float eg[NN];

typedef struct {
  int mult; double dt, rho, s2, beta;
  float q[NN][W] __attribute__((aligned(64)));
  double et[W];              /* true e */
  double wacc[W], bacc[W];
  float km1[NN/2+1];
  double v[W], mu3[W], mu4[W];
  long nsmallL, nclip, ngate;
} level_t;

#define NDI 40
#define NRB 6
#define NRW 5
#define NBD 5
#define NR2 16
/* record layout per lane and level */
enum { F_ID, F_RE, F_V, F_BAL, F_C2, F_A, F_E2, F_DI, F_DB=F_DI+NDI, F_DW=F_DB+NRB,
       F_BD=F_DW+NRW, F_R2=F_BD+NBD, NF=F_R2+NR2 };

typedef struct { double s[NF][W]; } acc_t;

/* Lagrange weights (6 points, offsets -2..3) for value and derivative at theta in [0,1) */
static inline void lag6(double t,double *w,double *dw){
  static const double nd[6]={-2,-1,0,1,2,3};
  static const double den[6]={-120,24,-12,12,-24,120};
  double f[6]; for(int i=0;i<6;i++) f[i]=t-nd[i];
  double pre[7],suf[7],dpre[7],dsuf[7];
  pre[0]=1; dpre[0]=0; for(int i=0;i<6;i++){pre[i+1]=pre[i]*f[i]; dpre[i+1]=dpre[i]*f[i]+pre[i];}
  suf[6]=1; dsuf[6]=0; for(int i=5;i>=0;i--){suf[i]=suf[i+1]*f[i]; dsuf[i]=dsuf[i+1]*f[i]+suf[i+1];}
  for(int i=0;i<6;i++){ w[i]=pre[i]*suf[i+1]/den[i]; dw[i]=(dpre[i]*suf[i+1]+pre[i]*dsuf[i+1])/den[i]; } }

/* add to hn (one lane) the correction so that de*sum(hn*g) = int h g, kinks at +-L */
static void kink_correct(float (*hn)[W], int n, double M, double L){
  for(int side=0;side<2;side++){
    double pos = ((side? -L: L) + H)/de;       /* grid coordinate */
    int j0=(int)floor(pos); double th=pos-j0;
    double w[6],dw[6]; lag6(th,w,dw);
    double B2=th*th-th+1.0/6, B3=th*th*th-1.5*th*th+0.5*th;
    /* jumps of (h g)' and (h g)'' in terms of g, g' */
    double sgn = side? -1.0: 1.0;
    /* int = T + de^2/2 B2 J1 - de^3/6 B3 J2;  J1 = sgn*M*g, J2 = sgn*2M*g' */
    double c1 = de*de*0.5*B2*sgn*M, c2 = -de*de*de/6*B3*sgn*2*M/de;
    for(int i=0;i<6;i++) hn[j0-2+i][n] += (float)((c1*w[i]+c2*dw[i])/de); } }

static void step(level_t *lv, acc_t *ac){
  const double dt=lv->dt;
  static v8 hn[NN];
  v8 *q=(v8*)lv->q;
  double M[W], L[W]; v8 Mf, Lf;
  for(int n=0;n<W;n++){
    double lr = (gam==0&&del==0)? 0.0 : log(lv->v[n]/vb);
    L[n]=L0*(gam==0?1.0:exp(gam*lr)); M[n]=M0*(del==0?1.0:exp(del*lr)); Mf[n]=M[n]; Lf[n]=L[n]; }
  for(int j=0;j<NN;j++){ float e=eg[j]; v8 t=(float)fabsf(e)-Lf; t=vsel(t>0.f,t,(v8)0.f);
    hn[j]=Mf*t*(e<0?-1.f:1.f); }
  if(L0>0) for(int n=0;n<W;n++){
    if(L[n]>3.2*de && L[n]<H-4*de) kink_correct((float(*)[W])hn,n,M[n],L[n]); else lv->nsmallL++; }

  v8 hbar=0, chat=0, A=0, he2=0, he3=0, he4=0;
  for(int j=0;j<NN;j++){ float e=eg[j], sg = e<0?-1.f:1.f;
    v8 hq=hn[j]*q[j]; v8 hqe=hq*e, hqe2=hqe*e, hqe3=hqe2*e;
    hbar+=hq; chat+=hqe; A+=hq*sg; he2+=hqe2; he3+=hqe3; he4+=hqe3*e; }
  v8 sA=0, sC=0, sP=0, sE=0;
  for(int j=0;j<NN;j++){ float e=eg[j], sg = e<0?-1.f:1.f;
    v8 hj=hn[j], qj=q[j]; v8 on=vsel(fabsf(e)-Lf>0.f,(v8)1.f,(v8)0.f)*qj;
    sA+=hj*hj*sg*qj; sC+=hj*hj*e*qj; sP+=on*sg; sE+=on*e; }
  v8 qmin=0, qfar=0;
  for(int j=0;j<NN;j++){ qmin=vsel(q[j]<qmin,q[j],qmin); if(fabsf(eg[j])>4.f) qfar+=vsel(q[j]<0.f,-q[j],q[j]); }
  v8 q2=0, q3=0, q2e=0;                                   /* E h^2, E h^3, E h^2 e^2 (node sums) */
  for(int j=0;j<NN;j++){ float e=eg[j]; v8 hq=hn[j]*q[j]; v8 h2=hn[j]*hq; q2+=h2; q3+=hn[j]*h2; q2e+=h2*e*e; }
  if(L0==0) for(int n=0;n<W;n++) A[n]+=(float)(de*M[n]*q[NN/2][n]/6);

  v8 dIf, hbf; double x[W], dB[W], dW[W];
  for(int n=0;n<W;n++){
    double hb=hbar[n]*de, c=chat[n]*de, Ab=A[n]*de, v=lv->v[n], m3=lv->mu3[n], m4=lv->mu4[n];
    double et=lv->et[n];
    double t=fabs(et)-L[n]; t=t>0?t:0; x[n]=M[n]*copysign(t,et);
    dB[n]=lv->bacc[n]; dW[n]=lv->wacc[n];
    double dI = x[n]*dt + dB[n] - hb*dt;
    dIf[n]=dI; hbf[n]=hb;
    const double gate = (qmin[n] < -1e-3f || qfar[n]*de > 1e-4 || c < 0 || c > 2.5 || fabs(hb) > 10 || v > 3) ? 0.0 : 1.0;   /* fixed definition of a normal state */ lv->ngate += gate==0.0;
    double g2 = he2[n]*de - hb*v;
    double g3 = he3[n]*de - hb*m3 - 3*v*c;
    double g4 = he4[n]*de - hb*m4 - 4*m3*c;
    double Pn=sP[n]*de*M[n], En=sE[n]*de*M[n];
    double gA = sA[n]*de - hb*Ab - c*Pn;                    /* noise coefficient of E|h| */
    double gc = sC[n]*de - hb*c - c*(hb+En);                /* noise coefficient of E[h e] */
    double f = c - kappa*Ab, re = x[n]*et - kappa*fabs(x[n]);
    ac->s[F_ID][n]+=f*dt; ac->s[F_RE][n]+=re*dt; ac->s[F_V][n]+=v*dt;
    ac->s[F_BAL][n]+=(1-2*a*v-c*c)*dt; ac->s[F_C2][n]+=c*c*dt; ac->s[F_A][n]+=Ab*dt;
    ac->s[F_E2][n]+=(et*et-v)*dt;
    double di[22]={g2,g2*v,g2*v*v,g2*v*v*v,g4,g4*v,m3*g3,m3*g3*v,m3*c,hb*c,hb,hb*g3,
      gA,gA*v,gc,gc*v,gA*Ab,gc*c,g2*c,g2*Ab,g2*c*c,gA*v*v};
    for(int i=0;i<22;i++) ac->s[F_DI+i][n]+=gate*di[i]*dI;
    {  /* higher-order martingale increments of the discrete step: exact zero mean given the public state */
      double m2=q2[n]*de, m3h=q3[n]*de, Vh=m2-hb*hb, M3=m3h-3*hb*m2+2*hb*hb*hb;
      double k2=q2e[n]*de-2*hb*(he2[n]*de)+hb*hb*v-Vh*v-2*c*c;
      double Q=dI*dI-dt-dt*dt*Vh, C=dI*dI*dI-3*dt*dI-dt*dt*dt*M3;
      double fq[12]={1,v,v*v,k2,k2*v,g2*g2,g2*g2*v,c*c,Vh,Ab,c,Vh*v};
      double fc[6]={g2,g2*v,k2*g2,hb,Vh*g2,c*c*g2};
      for(int i=0;i<12;i++) ac->s[F_DI+22+i][n]+=gate*fq[i]*Q;
      for(int i=0;i<6;i++) ac->s[F_DI+34+i][n]+=gate*fc[i]*C;
    }
    double rb[NRB]={g2,g2*v,et,x[n],et*v,et*et*et};
    for(int i=0;i<NRB;i++) ac->s[F_DB+i][n]+=rb[i]*dB[n];
    double rw[NRW]={et,x[n],et*v,et*et*et,g2};
    for(int i=0;i<NRW;i++) ac->s[F_DW+i][n]+=rw[i]*dW[n];
    { double QB=dB[n]*dB[n]-dt, QW=dW[n]*dW[n]-lv->s2, P=dB[n]*dW[n], on=(x[n]!=0), e2=et*et;
      double fb[5]={1,v,e2,on,c*c}, fp[6]={1,v,e2,on,et*g2,et*hb};
      for(int i=0;i<5;i++){ ac->s[F_R2+i][n]+=fb[i]*QB; ac->s[F_R2+5+i][n]+=fb[i]*QW; }
      for(int i=0;i<6;i++) ac->s[F_R2+10+i][n]+=fp[i]*P; }
  }
  /* Bayes update */
  v8 s0=0, s1=0; float dtf=dt;
  for(int j=0;j<NN;j++){ float e=eg[j];
    v8 u=hn[j]-hbf;
    v8 qq=q[j]*vfexp(u*dIf-0.5f*dtf*u*u);
    q[j]=qq; s0+=qq; s1+=qq*e; }
  v8 m=s1/s0, is0=1.f/s0;
  /* forward transform, two real lanes per complex lane */
  static v4 re_[2][NN], im_[2][NN];
  for(int j=0;j<NN;j++){ v8 t=q[j]*is0; re_[0][j]=t.lo; im_[0][j]=t.hi; }
  v4 *zr,*zi;
  fft4(re_[0],im_[0],re_[1],im_[1],-1.f,&zr,&zi);
  static v8 Yr[2][NN], Yi[2][NN];
  /* everything in increment form (operator minus identity) so float rounding does not bias */
  v8 c1=0.f, ci=0.f, dc, wi;
  for(int n=0;n<W;n++){ double th=(M_PI/H)*(double)m[n], sh=sin(0.5*th); dc[n]=-2*sh*sh; wi[n]=sin(th); }
  float inN=1.f/NN;
  for(int k=0;k<=NN/2;k++){
    int k2=(NN-k)&(NN-1);
    float km1=lv->km1[k], om=(float)(M_PI*k/H);
    if(k==NN/2) om=0;
    v4 ar=zr[k], ai=zi[k], br=zr[k2], bi=-zi[k2];     /* Z_k, conj Z_-k */
    v8 Qr=__builtin_shufflevector(0.5f*(ar+br), 0.5f*(ai-bi), 0,1,2,3,4,5,6,7)*inN;
    v8 Qi=__builtin_shufflevector(0.5f*(ai+bi), -0.5f*(ar-br), 0,1,2,3,4,5,6,7)*inN;
    v8 Kr=km1*(1.f+c1)+c1, Ki=(km1+1.f)*ci;          /* kern*cis - 1 */
    v8 Pr=Qr*Kr-Qi*Ki, Pi=Qr*Ki+Qi*Kr;              /* increment of the transform */
    if(k==NN/2) Pi=0;
    v8 Tr=Qr+Pr, Ti=Qi+Pi;
    /* Y = F0inc + i F1,  F1hat = i om T */
    Yr[0][k]=Pr - om*Tr;       Yi[0][k]=Pi - om*Ti;
    if(k>0 && k<NN/2){ Yr[0][k2]=Pr + om*Tr; Yi[0][k2]=-Pi - om*Ti; }
    v8 t=c1*(1.f+dc)-ci*wi+dc; ci=ci*(1.f+dc)+(1.f+c1)*wi; c1=t; }
  v8 *or_,*oi;
  fft8(Yr[0],Yi[0],Yr[1],Yi[1],+1.f,&or_,&oi);
  float beta=lv->beta;
  v8 t0=0,t2=0,t3=0,t4=0; i8 nbad=0;
  for(int j=0;j<NN;j++){ float e=eg[j];
    v8 qq=(q[j]*is0+(or_[j]+beta*e*oi[j]))*mask[j];
    i8 bad=qq<-2e-3f; nbad-=bad; v8 qe2=qq*e*e, qe3=qe2*e;
    q[j]=qq; t0+=qq; t2+=qe2; t3+=qe3; t4+=qe3*e; }
  for(int n=0;n<W;n++) if(nbad[n]){     /* rare runaway of the far field: empty it (counted) */
    lv->nclip++;
    float z0=0,z2=0,z3=0,z4=0;
    for(int j=0;j<NN;j++){ float e=eg[j]; float z=((float(*)[W])q)[j][n];
      if(fabsf(e)>L[n]+1.2 || z<-2e-3f) z=0;
      ((float(*)[W])q)[j][n]=z; z0+=z; z2+=z*e*e; z3+=z*e*e*e; z4+=z*e*e*e*e; }
    t0[n]=z0; t2[n]=z2; t3[n]=z3; t4[n]=z4; }
  v8 inv=1.f/(t0*(float)de);
  for(int j=0;j<NN;j++) q[j]*=inv;
  for(int n=0;n<W;n++){
    lv->v[n]=(double)t2[n]/t0[n]; lv->mu3[n]=(double)t3[n]/t0[n]; lv->mu4[n]=(double)t4[n]/t0[n];
    lv->et[n]=lv->rho*lv->et[n]+dW[n]-lv->rho*(double)m[n];
    lv->wacc[n]=0; lv->bacc[n]=0; lv->nclip+=nbad[n]; }
}

int main(int argc,char**argv){
  if(argc<18){ fprintf(stderr,"usage: a k M0 L0 gam del vb H d mults(1,2,4) Tburn Tbatch nbatch seed outfile label sigcheck\n"); return 1; }
  a=atof(argv[1]); kk=atof(argv[2]); M0=atof(argv[3]); L0=atof(argv[4]); gam=atof(argv[5]); del=atof(argv[6]); vb=atof(argv[7]);
  H=atof(argv[8]); d=atof(argv[9]); kappa=sqrt(2*kk);
  int mult[MAXLEV], nlev=0; { char *s=strdup(argv[10]); for(char*t=strtok(s,",");t;t=strtok(NULL,",")) mult[nlev++]=atoi(t); }
  double Tburn=atof(argv[11]), Tbatch=atof(argv[12]); int nbatch=atoi(argv[13]); uint64_t seed=strtoull(argv[14],0,10);
  FILE*out=fopen(argv[15],"wb"); if(!out){perror("out");return 1;}
  de=2*H/NN;
  if(getenv("EC")) Ecut=atof(getenv("EC"));
  for(int j=0;j<NN;j++) mask[j]=fabs(-H+j*de)<=Ecut?1:0;
  if(getenv("FA")) filt_a=atof(getenv("FA")); if(getenv("FP")) filt_p=atof(getenv("FP"));
  for(int j=0;j<NN;j++){ eg[j]=-H+j*de; twr[j]=cos(2*M_PI*j/NN); twi[j]=sin(2*M_PI*j/NN); }
  zig_init();
  rng_t rg[W]; for(int n=0;n<W;n++) seed_rng(&rg[n], seed*1000003ULL+n*7919ULL+17);
  long lcm=1; for(int i=0;i<nlev;i++){ long x=lcm,y=mult[i]; while(y){long t=x%y;x=y;y=t;} lcm=lcm/x*mult[i]; }
  level_t *lv=aligned_alloc(64, sizeof(level_t)*nlev); memset(lv,0,sizeof(level_t)*nlev);
  double v0=1.0;
  for(int i=0;i<nlev;i++){ level_t*l=&lv[i]; l->mult=mult[i]; l->dt=d*mult[i]; l->rho=exp(-a*l->dt);
    l->s2=(1-l->rho*l->rho)/(2*a); l->beta=1/l->rho-1;
    for(int k=0;k<=NN/2;k++){ double om=M_PI*k/H; l->km1[k]=expm1(-0.5*l->s2/(l->rho*l->rho)*om*om - filt_a*pow(2.0*k/NN,filt_p)); }
    for(int n=0;n<W;n++){ double s0=0; for(int j=0;j<NN;j++){ l->q[j][n]=exp(-0.5*eg[j]*eg[j]/v0); s0+=l->q[j][n]; }
      for(int j=0;j<NN;j++) l->q[j][n]/=s0*de; l->v[n]=v0; l->mu3[n]=0; l->mu4[n]=3*v0*v0; l->et[n]=0; } }
  double rd=exp(-a*d), sd=sqrt((1-rd*rd)/(2*a)), sq=sqrt(d);
  long nb_steps=llround(Tbatch/d/lcm)*lcm, burn_steps=llround(Tburn/d/lcm)*lcm;
  double Tb=nb_steps*d;
  acc_t ac[MAXLEV];
  int hdr[8]={0x46494c54,nlev,W,NF,NN,0,0,0}; for(int i=0;i<nlev;i++) hdr[5]=hdr[5]*16+mult[i];
  fwrite(hdr,sizeof(int),8,out); double dh[2]={d,Tb}; fwrite(dh,sizeof(double),2,out);
  double bd0[MAXLEV][NBD][W];
  for(int b=-1;b<nbatch;b++){
    long ns = b<0? burn_steps: nb_steps;
    memset(ac,0,sizeof(ac));
    for(int i=0;i<nlev;i++) for(int n=0;n<W;n++){ level_t*l=&lv[i]; double v=l->v[n];
      bd0[i][0][n]=v; bd0[i][1][n]=v*v; bd0[i][2][n]=l->mu4[n]; bd0[i][3][n]=l->mu3[n]*l->mu3[n]; bd0[i][4][n]=l->et[n]*l->et[n]; }
    for(long it=0;it<ns;it++){
      double zw[W], zb[W]; for(int n=0;n<W;n++){ zw[n]=sd*gauss(&rg[n]); zb[n]=sq*gauss(&rg[n]); }
      for(int i=0;i<nlev;i++){ level_t*l=&lv[i];
        for(int n=0;n<W;n++){ l->wacc[n]=rd*l->wacc[n]+zw[n]; l->bacc[n]+=zb[n]; }
        if((it+1)%l->mult==0) step(l,&ac[i]); } }
    if(b<0) continue;
    for(int i=0;i<nlev;i++){ level_t*l=&lv[i];
      for(int n=0;n<W;n++){ double v=l->v[n];
        double e1[NBD]={v,v*v,l->mu4[n],l->mu3[n]*l->mu3[n],l->et[n]*l->et[n]};
        for(int k=0;k<NBD;k++) ac[i].s[F_BD+k][n]=e1[k]-bd0[i][k][n]; }
      for(int f=0;f<NF;f++) for(int n=0;n<W;n++) ac[i].s[f][n]/=Tb; }
    for(int n=0;n<W;n++) for(int i=0;i<nlev;i++){ double rec[NF]; for(int f=0;f<NF;f++) rec[f]=ac[i].s[f][n]; fwrite(rec,sizeof(double),NF,out); }
    fflush(out);
  }
  long ns=0; for(int i=0;i<nlev;i++) ns+=lv[i].nsmallL;
  long nc=0, ng=0; for(int i=0;i<nlev;i++){ nc+=lv[i].nclip; ng+=lv[i].ngate; }
  fprintf(stderr,"done; uncorrected-kink lane-steps: %ld; far-field resets: %ld; gated lane-steps: %ld\n",ns,nc,ng);
  fclose(out); return 0;
}
