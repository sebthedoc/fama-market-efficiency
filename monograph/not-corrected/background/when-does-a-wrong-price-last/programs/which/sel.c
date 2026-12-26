/* same equation as march_slow.py, marched to rest; args: b0 beta e0 y s X nB nz z0 z1 T up s1; s1 = extra small chance in ln B; prints phi as binary doubles */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int c,char**v){double b0=atof(v[1]),be=atof(v[2]),e0=atof(v[3]),y=atof(v[4]),s=atof(v[5]),X=atof(v[6]);int nB=atoi(v[7]),nz=atoi(v[8]);double z0=atof(v[9]),z1=atof(v[10]),T=atof(v[11]);int up=atoi(v[12]);double s1=c>13?atof(v[13]):0;
int W=nz+1;double dB=1./nB,dz=(z1-z0)/nz,D=.5*s*s/dz/dz;double*p=malloc((nB+1)*W*8),*q=malloc((nB+1)*W*8);
for(int i=0;i<=nB;i++)for(int j=0;j<W;j++){double B=i*dB,h=fmin(B,e0);p[i*W+j]=up?h:fmax(0,B-X);}
double gm=0;for(int i=0;i<=nB;i++)for(int k=0;k<=50;k++){double B=i*dB,e=e0*k/50;gm=fmax(gm,fabs(B*((b0+be*e)*(1-B)-1+z1)));gm=fmax(gm,fabs(B*((b0+be*e)*(1-B)-1+z0)));}
double dt=.9/(gm/dB+2*D+y+s1*s1/dB/dB);long N=T/dt;
for(long n=0;n<N;n++){double m=0;for(int i=0;i<=nB;i++){double B=i*dB,h=fmin(B,e0),l=fmax(0,B-X);double D1=.5*s1*s1*B*B/dB/dB;double*P=p+i*W,*U=i<nB?P+W:P,*L=i?P-W:P,*Q=q+i*W;
for(int j=0;j<W;j++){double e=P[j],g=B*((b0+be*e)*(1-B)-1+z0+j*dz);double a=j?P[j-1]:P[j],b=j<nz?P[j+1]:P[j];
double r=e+dt*(g*(U[j]-L[j])/(2*dB)+fmax(D1,fabs(g)/(2*dB))*(U[j]+L[j]-2*e)+D*(a+b-2*e)-y*(e-e0));r=r>h?h:r;r=r<l?l:r;double d=fabs(r-e);m=d>m?d:m;Q[j]=r;}}
double*t=p;p=q;q=t;if(m<1e-8*dt&&n>1000)break;}
fwrite(p,8,(nB+1)*W,stdout);return 0;}
