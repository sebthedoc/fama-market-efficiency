/* Returns when correctors foresee everything (small, no fear of risk, ample money, bill h a year of a unit).
   Equilibrium: e(t)=min over s>=t of [max(0,F-V)(s)+h(s-t)], F and V driven by e. Whole path by damped iteration.
   args: a2 bill(share of E) push start(-1 = course without bettors, else constant height) H dt damp iterations m */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static double a1=.8,w=.14,p=.05,k=.9,E,n0,b,q1,q2,qv,c1,c2,cv,F0,G0,V0;
static void drive(const double*e,double*g,int N){double F=F0,G=G0,V=V0;for(int i=0;i<N;i++){g[i]=F+G-V;double x=e?e[i]:g[i];if(x<0)x=0;double S=F+G,r=S<1?b*(1-S)*x:0;F=F*q1+r*c1;G=G*q2+r*c2;V=V*qv+x*cv;}}
int main(int c,char**v){double a2=atof(v[1]),hh=atof(v[2]),push=atof(v[3]),st=atof(v[4]),H=atof(v[5]),dt=atof(v[6]),d0=atof(v[7]),m=c>9?atof(v[9]):3;long it=atol(v[8]);if(c>10)w=atof(v[10]);
 n0=1+k/w;E=(1-1/m)/n0;double D=(1-p)/a1+p/a2,h=hh*E;b=n0*m/D;q1=exp(-a1*dt);q2=exp(-a2*dt);qv=exp(-w*dt);c1=(1-p)*(1-q1)/a1;c2=p*(1-q2)/a2;cv=k*(1-qv)/w;
 F0=push*(1-1/m)*(1-p)/a1/D;G0=push*(1-1/m)*p/a2/D;V0=k/w*E;int N=H/dt,M=.7*N;double*e=malloc(8*N),*g=malloc(8*N),*t=malloc(8*N),*B=malloc(8*N),best=1e9;
 drive(0,g,N);double fm=0,ft=0;for(int i=0;i<M;i++){double x=g[i]>0?g[i]:0;fm+=x/M;if(x>ft)ft=x;}
 for(int i=0;i<N;i++)e[i]=st<0?(g[i]>0?g[i]:0):st*E;long j;
 for(j=0;j<it;j++){drive(e,g,N);double y=g[N-1]>0?g[N-1]:0;t[N-1]=y;for(int i=N-2;i>=0;i--){double z=g[i]>0?g[i]:0;y=y+h*dt<z?y+h*dt:z;t[i]=y;}
  double r=0;for(int i=0;i<M;i++){double z=fabs(t[i]-e[i]);if(z>r)r=z;}if(r<best){best=r;for(int i=0;i<N;i++)B[i]=e[i];}if(r<1e-3*E)break;for(int i=0;i<N;i++)e[i]+=d0*(t[i]-e[i]);}
 double mean=0,top=0,sh=0,late=0;for(int i=0;i<M;i++){mean+=B[i]/M;if(B[i]>top)top=B[i];if(B[i]>.1*E)sh+=1./M;if(i>M/2)late+=2*B[i]/M;}
 printf("a2 %.2f w %.2f m %.1f bill %.3f push %.2f start %4.1f dt %.2f | residual %.4f after %ld | no bettors: top %.2f mean %.2f | foreseeing: top %.2f mean %.2f (second half %.2f) above .1 for %.0f%% |",a2,w,m,hh,push,st,dt,best/E,j,ft/E,fm/E,top/E,mean/E,late/E,100*sh);
 for(int i=0;i<M;i+=(int)(10/dt))printf(" %.2f",B[i]/E);printf("\n");}
