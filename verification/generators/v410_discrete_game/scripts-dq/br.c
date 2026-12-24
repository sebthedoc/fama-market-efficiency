/* Outer IVP by RK4 + Newton continuation in kap. units m=a=sz=1. usage: br dir(+1/-1) */
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
typedef long double R;
static R dawson(R x){ R s=0; /* rk-free: series e^{-x^2} sum x^{2n+1}/(n!(2n+1)) */ R t=x; for(int n=0;n<200;n++){ s+=t/(2*n+1); t*=x*x/(n+1); if(fabsl(t)<1e-25L)break;} return expl(-x*x)*s; }
static void f(R k,R G,const R*y,R*d){ R b=2/y[0]-k,P=G-y[2]/2; d[0]=y[1]; d[1]=2/(b*b)*(P*y[1]+y[0]*(1-y[0]/2)); d[2]=y[3]; d[3]=2/(b*b)*(P*y[3]+y[2]); }
static R Fmin,Fmax;
static void ivp(R k,R G,R de,R T,int n,R*y){ y[0]=1;y[1]=0;y[2]=-de;y[3]=1; R h=T/n,a[4],b[4],c[4],d[4],z[4]; Fmin=9;Fmax=-9;
 for(int i=0;i<n;i++){ R F=(2/y[0]-k)*y[3]; if(F<Fmin)Fmin=F; if(F>Fmax)Fmax=F;
  f(k,G,y,a); for(int j=0;j<4;j++)z[j]=y[j]+h/2*a[j]; f(k,G,z,b); for(int j=0;j<4;j++)z[j]=y[j]+h/2*b[j]; f(k,G,z,c); for(int j=0;j<4;j++)z[j]=y[j]+h*c[j]; f(k,G,z,d); for(int j=0;j<4;j++)y[j]+=h/6*(a[j]+2*b[j]+2*c[j]+d[j]); } }
static void res(R k,const R*X,R*r,R*y){ ivp(k,X[0],X[1],X[2],2000,y); R c=1-k,b=2/y[0]-k,eta=-y[2]/(2*c),D=dawson(eta); r[0]=(b*y[3]-2*c)/c; r[1]=(2/y[0]-1-2*X[0]*D)/c; r[2]=(b*y[1]/(y[0]*y[0])-X[0]*(1-2*eta*D))/c; }
static int newton(R k,R*X){ R r[3],q[3],y[4],J[3][4]; for(int it=0;it<40;it++){ res(k,X,r,y); R m=0; for(int i=0;i<3;i++)m+=fabsl(r[i]); if(!(m<1e6))return 0; if(m<1e-15L)return 1;
  for(int j=0;j<3;j++){ R Z[3]={X[0],X[1],X[2]},h=1e-9L*fabsl(X[j]); Z[j]+=h; res(k,Z,q,y); for(int i=0;i<3;i++)J[i][j]=(q[i]-r[i])/h; } for(int i=0;i<3;i++)J[i][3]=-r[i];
  for(int p=0;p<3;p++){ int b=p; for(int i=p;i<3;i++)if(fabsl(J[i][p])>fabsl(J[b][p]))b=i; for(int j=0;j<4;j++){R t=J[p][j];J[p][j]=J[b][j];J[b][j]=t;} for(int i=0;i<3;i++)if(i!=p){R t=J[i][p]/J[p][p];for(int j=p;j<4;j++)J[i][j]-=t*J[p][j];}}
  R st=0; for(int j=0;j<3;j++){ R d=J[j][3]/J[j][j]; st+=fabsl(d/X[j]); X[j]+=d; } if(st<1e-15L){res(k,X,r,y);return 1;} } return 1; }
int main(int ac,char**av){ int dir=atoi(av[1]); R l=logl(.3162277660168379332L/(1-.3162277660168379332L)); R X[3]={.67285828L,1.645986L,1.18712L},Xp[3],y[4],r[3]; newton(.3162277660168379332L,X); for(int j=0;j<3;j++)Xp[j]=X[j];
 R dl=.05*dir; for(int i=0;i<=240;i++){ R lk=l+i*dl,k=1/(1+expl(-lk)); R Z[3]; for(int j=0;j<3;j++)Z[j]=i?X[j]*X[j]/Xp[j]:X[j]; if(!newton(k,Z)){printf("fail k=%Lg\n",k);break;} for(int j=0;j<3;j++){Xp[j]=X[j];X[j]=Z[j];} res(k,X,r,y); R c=1-k;
  printf("%.10Lf %.4Le %.12Lf %.12Lf %.10Lf %.10Lf %.10Lf %.6Lf %.6Lf %.1Le\n",k,c,X[0],X[1],X[2],1/y[0],-y[2]/(2*c),Fmin/(2*c),Fmax/(2-k),fabsl(r[0])+fabsl(r[1])+fabsl(r[2])); } }
