/* The market with a rebate r per unit traded: exact filter on a lattice.
   Value: d mu = -a mu dt + dW (variance rate 1), a random walk on the lattice dx*Z with the right mean and
   second moment per step. Flow: dQ = X dt + dZ, X = T(e + r sgn e) (or X = B sgn e if T = 0), e = mu - p,
   p = mean of mu given the flow. The posterior is carried on a moving window of lattice points.
   Everything is averaged over the posterior, not over single values, which lowers the noise.
   usage: rebate_filter a T r B dt dx H seed
   output: a T r B dt dx H seed | V  E|e|  X2  X2hidden  m */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint64_t S[4];
static uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static uint64_t nx(void){uint64_t r=rotl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rotl(S[3],45);return r;}
static double U(void){return ((nx()>>11)+0.5)/9007199254740992.0;}
static double G(void){static int have=0;static double g;if(have){have=0;return g;}
  double r=sqrt(-2*log(U())),t=6.283185307179586*U();g=r*sin(t);have=1;return r*cos(t);}
#define MAXN 4096
int main(int c,char**v){
  if(c<9)return 1;
  double a=atof(v[1]),T=atof(v[2]),r=atof(v[3]),B=atof(v[4]),dt=atof(v[5]),dx=atof(v[6]),H=atof(v[7]);
  uint64_t z=strtoull(v[8],0,10)+0x9E3779B97F4A7C15ull;
  for(int i=0;i<4;i++){z+=0x9E3779B97F4A7C15ull;uint64_t y=z;y=(y^(y>>30))*0xBF58476D1CE4E5B9ull;y=(y^(y>>27))*0x94D049BB133111EBull;S[i]=y^(y>>31);}
  double half=9.0; int n=2*(int)(half/dx)+1; if(n>=MAXN)return 2;
  static double w[MAXN],q[MAXN],h[MAXN];
  long j0=-(n-1)/2;                      /* lattice index of cell 0 */
  double pr=dt/(2*dx*dx); if(pr>0.5)return 3;
  for(int i=0;i<n;i++){double m=(j0+i)*dx;w[i]=exp(-m*m/2);}
  double sm=0;for(int i=0;i<n;i++)sm+=w[i];for(int i=0;i<n;i++)w[i]/=sm;
  long N=(long)(H/dt),burn=(long)(20/dt);double sV=0,sA=0,sX=0,sXh=0,sm1=0,sq=sqrt(dt);long cnt=0;
  double base=B; if(T>0)base=T*r;
  for(long t=0;t<N+burn;t++){
    double p=0;for(int i=0;i<n;i++)p+=w[i]*(double)i; p=(p+j0)*dx;
    double V=0,A=0,X=0,XX=0,M=0;
    for(int i=0;i<n;i++){double e=(j0+i)*dx-p;double hi=T*e+(e>0?base:-base);h[i]=hi;
      V+=w[i]*e*e;A+=w[i]*fabs(e);X+=w[i]*hi;XX+=w[i]*hi*hi;M+=w[i]*hi*e;}
    if(t>=burn){sV+=V;sA+=A;sX+=XX;sXh+=XX-X*X;sm1+=M;cnt++;}
    double u=U(),cu=0;int k=0;for(;k<n-1;k++){cu+=w[k];if(cu>u)break;}
    double dQ=h[k]*dt+sq*G(),s2=0;
    for(int i=0;i<n;i++){q[i]=w[i]*exp(h[i]*dQ-0.5*h[i]*h[i]*dt);s2+=q[i];}
    double is=1/s2;
    for(int i=0;i<n;i++)w[i]=q[i]*is*(1-2*pr);
    for(int i=1;i<n;i++){double m=(j0+i-1)*dx;w[i]+=q[i-1]*is*(pr-a*m*dt/(2*dx));}
    for(int i=0;i<n-1;i++){double m=(j0+i+1)*dx;w[i]+=q[i+1]*is*(pr+a*m*dt/(2*dx));}
    long sh=(long)floor(p/dx)-(j0+(n-1)/2);
    if(labs(sh)*dx>1.0){ /* move the window by whole cells */
      if(sh>0){memmove(w,w+sh,(n-sh)*sizeof(double));memset(w+n-sh,0,sh*sizeof(double));}
      else{memmove(w-sh,w,(n+sh)*sizeof(double));memset(w,0,-sh*sizeof(double));}
      j0+=sh;}
  }
  printf("%g %g %g %g %g %g %g %s | %.6f %.6f %.6f %.6f %.6f\n",a,T,r,B,dt,dx,H,v[8],sV/cnt,sA/cnt,sX/cnt,sXh/cnt,sm1/cnt);
  return 0;}
