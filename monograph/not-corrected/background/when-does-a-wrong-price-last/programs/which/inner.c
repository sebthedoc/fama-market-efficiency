/* The flat part of the border. Near z1 put z = z1 + s*zeta; as s->0 the growth no longer sees zeta, only the chance does:
   e_t = B[b(e)(1-B)-a+z1] e_B + (1/2) e_zetazeta + y(e0-e),  0<=e<=min(B,e0), a=v=1, b=b0+beta e.
   Conservative monotone scheme (Engquist-Osher) in B: a layer in B moves at the averaged growth, as with a small constant chance.
   Left half starts on the ending path, right half on the lasting one. Printed: where the front is, in time. args: b0 beta e0 y z1 nB nzeta R T */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
double b0,be,e0,y,z;static inline double G(double e,double B){return B*((b0*e+be*e*e/2)*(1-B)-(1-z)*e);}
int nB;double dB;double *em,*Gm;
static void step(double*p,double*q,int W,double dt,double D){ /* p[i*W+j] */
 for(int j=0;j<W;j++){double fl=0;for(int i=1;i<=nB;i++){double B=i*dB,e=p[i*W+j],h=fmin(B,e0),fr;
  if(i<nB){double Bh=B+dB/2;fr=G(fmax(p[(i+1)*W+j],em[i]),Bh)+G(fmin(e,em[i]),Bh)-Gm[i];}else fr=G(e,B+dB/2);
  if(i==1){double Bh=B-dB/2;fl=G(fmax(e,em[0]),Bh)+G(fmin(p[j],em[0]),Bh)-Gm[0];}
  double src=G(e,B+dB/2)-G(e,B-dB/2);double a=j?p[i*W+j-1]:e,c=j<W-1?p[i*W+j+1]:e;
  double r=e+dt*((fr-fl-src)/dB+D*(a+c-2*e)+y*(e0-e));fl=fr;q[i*W+j]=r>h?h:(r<0?0:r);}q[j]=0;}}
int main(int c,char**v){b0=atof(v[1]);be=atof(v[2]);e0=atof(v[3]);y=atof(v[4]);z=atof(v[5]);nB=atoi(v[6]);int nz=atoi(v[7]);double R=atof(v[8]),T=atof(v[9]);
 dB=1./nB;em=malloc(8*(nB+1));Gm=malloc(8*(nB+1));for(int i=0;i<=nB;i++){double B=(i+.5)*dB;double m=B<1?((1-z)/(1-B)-b0)/be:9;m=fmin(9,fmax(-9,m));em[i]=m;Gm[i]=G(m,B);}
 double gm=0;for(int i=0;i<=nB;i++)for(int k=0;k<=20;k++){double B=i*dB;gm=fmax(gm,fabs(B*((b0+be*e0*k/20)*(1-B)-1+z)));}
 double dt1=.45*dB/gm;double*A=calloc(nB+1,8),*E=calloc(nB+1,8),*q=calloc(nB+1,8),*t;for(int i=0;i<=nB;i++){A[i]=fmin(i*dB,e0);}
 long N=8/y/dt1;for(long n=0;n<N;n++){step(A,q,1,dt1,0);t=A;A=q;q=t;}for(long n=0;n<N;n++){step(E,q,1,dt1,0);t=E;E=q;q=t;}
 int k=.6*nB;printf("z=%.4f at B=.6: lasting %.4f ending %.4f |",z,A[k],E[k]);if(A[k]-E[k]<.01){printf(" only one state\n");return 0;}
 int W=nz;double dz=2*R/nz,D=.5/dz/dz,dt=.9/(2*gm/dB+2*D+y);double*P=malloc(8L*(nB+1)*W),*Q=malloc(8L*(nB+1)*W);for(int i=0;i<=nB;i++)for(int j=0;j<W;j++)P[i*W+j]=j<W/2?E[i]:A[i];
 double mid=(A[k]+E[k])/2;N=T/dt;for(long n=0;n<=N;n++){if(n%(N/5)==0){int j=0;while(j<W&&P[k*W+j]<mid)j++;double x=j==0?-R:j==W?R:-R+dz*(j-1+(mid-P[k*W+j-1])/(P[k*W+j]-P[k*W+j-1])+.5);printf(" %.2f",x);}step(P,Q,W,dt,D);t=P;P=Q;Q=t;}
 printf("  (front in time; up = the end spreads)\n");return 0;}
