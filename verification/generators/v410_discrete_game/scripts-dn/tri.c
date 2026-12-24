/* Three-state capacity game, sigma_z=1. Semi-Lagrangian marching of the values W_i in the public belief.
   coordinates: pi1=sin^2 z1, pi3=(1-pi1) sin^2 z3, pi2=(1-pi1) cos^2 z3 (square roots resolved at every face).
   usage: tri kap nz dt T mode [eps]; mode 0: binomial chain (V0=1,a=1); mode 1: two states 1<->3 (validation, read on face pi2=0); mode 2: uniform jumps 3 states */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define NF 5
static int n; static double kap,dt,eps,mu[3],A[3][3],dz; static double *W[NF],*N[NF],*X[3]; static signed char *pat;
#define I(i,j) ((i)*(n+1)+(j))
static void cub(double t,double*w){ w[0]=-t*(t-1)*(t-2)/6; w[1]=(t+1)*(t-1)*(t-2)/2; w[2]=-(t+1)*t*(t-2)/2; w[3]=(t+1)*t*(t-1)/6; }
static void interp(double z1,double z3,int nf,double*out){ double a=z1/dz,b=z3/dz; int i=(int)a,j=(int)b; if(i<1)i=1; if(i>n-2)i=n-2; if(j<1)j=1; if(j>n-2)j=n-2; double u[4],v[4]; cub(a-i,u); cub(b-j,v);
 for(int f=0;f<nf;f++){ double s=0; for(int p=0;p<4;p++){ double r=0; double*q=W[f]+I(i-1+p,j-1); for(int k=0;k<4;k++)r+=v[k]*q[k]; s+=u[p]*r; } out[f]=s; } }
static int solve(double M[3][3],double*e,int pt,double*x,double*viol){ int s[3]={pt%3-1,(pt/3)%3-1,pt/9-1}; double B[3][4]; for(int i=0;i<3;i++){ for(int j=0;j<3;j++)B[i][j]=s[i]?M[i][j]-(i==j)*eps:(i==j); B[i][3]=s[i]?kap*s[i]-e[i]:0; }
 for(int p=0;p<3;p++){ int b=p; for(int i=p+1;i<3;i++)if(fabs(B[i][p])>fabs(B[b][p]))b=i; if(fabs(B[b][p])<1e-13){*viol=1e9;return 0;} if(b!=p)for(int j=0;j<4;j++){double t=B[p][j];B[p][j]=B[b][j];B[b][j]=t;} for(int i=0;i<3;i++)if(i!=p){double t=B[i][p]/B[p][p]; for(int j=p;j<4;j++)B[i][j]-=t*B[p][j];} }
 double v=0; for(int i=0;i<3;i++)x[i]=B[i][3]/B[i][i]; for(int i=0;i<3;i++){ if(s[i]){ if(s[i]*x[i]<0)v+=-s[i]*x[i]*.1; } else { double h=e[i]; for(int j=0;j<3;j++)h+=M[i][j]*x[j]; if(fabs(h)>kap)v+=fabs(h)-kap; } } double xm=fabs(x[0])+fabs(x[1])+fabs(x[2]); if(xm>60/sqrt(dt))v+=1; *viol=v; return v<1e-9; }
int main(int c,char**v){ kap=atof(v[1]); n=atoi(v[2]); dt=atof(v[3]); double T=atof(v[4]); int mode=atoi(v[5]); eps=c>6?atof(v[6]):1e-3; dz=M_PI/2/n; int S=(n+1)*(n+1);
 for(int f=0;f<NF;f++){W[f]=calloc(S,8);N[f]=calloc(S,8);} for(int i=0;i<3;i++)X[i]=calloc(S,8); pat=calloc(S,1); memset(pat,13,S);
 if(mode==0){ mu[0]=-sqrt(2);mu[1]=0;mu[2]=sqrt(2); double B[3][3]={{-1,1,0},{.5,-1,.5},{0,1,-1}}; memcpy(A,B,sizeof A);} else if(mode==1){ mu[0]=-1;mu[1]=0;mu[2]=1; double B[3][3]={{-.5,0,.5},{.5,-1,.5},{.5,0,-.5}}; memcpy(A,B,sizeof A);} else { double m=sqrt(1.5); mu[0]=-m;mu[1]=0;mu[2]=m; double r=1/3.; double B[3][3]={{-2*r,r,r},{r,-2*r,r},{r,r,-2*r}}; memcpy(A,B,sizeof A);}
 double e0=exp(-.0); (void)e0; int steps=(int)(T/dt+.5); double sq=sqrt(dt); long bad=0; double prev[NF]; int ref=mode==1?I(n/2,n):I((int)(asin(mode==0?.5:sqrt(1/3.))/dz+.5),(int)(asin(sqrt(mode==0?1/3.:.5))/dz+.5)); int win=(int)(2/dt); double e1=eps; double lam=mode==1?1:1.2; for(int i=0;i<=n;i++)for(int j=0;j<=n;j++){ double a=pow(sin(i*dz),2),f=pow(sin(j*dz),2),p=a*mu[0]+(1-a)*((1-f)*mu[1]+f*mu[2]); for(int q=0;q<3;q++)W[q][I(i,j)]=.5*(mu[q]-p)*(mu[q]-p)/lam; }
 for(int st=0;st<steps;st++){ eps=e1+.3*exp(-st*dt*3); bad=0; for(int i=0;i<=n;i++)for(int j=0;j<=n;j++){ int k=I(i,j); double z1=i*dz,z3=j*dz,s1=sin(z1),c1=cos(z1),s3=sin(z3),c3=cos(z3); double p[3]; p[0]=s1*s1; double r=c1*c1,f=s3*s3; p[2]=r*f; p[1]=r*(1-f); double pr=p[0]*mu[0]+p[1]*mu[1]+p[2]*mu[2],e[3],M[3][3];
   double x[3],best=1e18; for(int a=0;a<3;a++){ e[a]=mu[a]-pr; double*w=W[a]; double d1=i==0?(-3*w[k]+4*w[k+n+1]-w[k+2*(n+1)])/(2*dz):i==n?(3*w[k]-4*w[k-n-1]+w[k-2*(n+1)])/(2*dz):(i==1||i==n-1)?(w[k+n+1]-w[k-n-1])/(2*dz):(w[k+n+1]-w[k-n-1]+2*(w[k+2*(n+1)]-w[k-2*(n+1)]))/(10*dz); double d3=j==0?(-3*w[k]+4*w[k+1]-w[k+2])/(2*dz):j==n?(3*w[k]-4*w[k-1]+w[k-2])/(2*dz):(j==1||j==n-1)?(w[k+1]-w[k-1])/(2*dz):(w[k+1]-w[k-1]+2*(w[k+2]-w[k-2]))/(10*dz);
     double q1=.5*s1*c1*d1,q3=.5*s3*c3*d3; M[a][0]=q1; M[a][1]=-(1-f)*q1-q3; M[a][2]=-f*q1+q3; }
   int bp=pat[k]; double vi; if(!solve(M,e,bp,x,&vi)){ best=1e18; double y[3]; double sc=1e18; for(int pt=0;pt<27;pt++){ solve(M,e,pt,y,&vi); double cost=vi<1e-9?-1/(1+fabs(y[0]-X[0][k])+fabs(y[1]-X[1][k])+fabs(y[2]-X[2][k])):vi; if(cost<sc){sc=cost;best=vi;bp=pt;memcpy(x,y,sizeof x);} } if(best>1e-9)bad++; pat[k]=bp; }
   double xb=p[0]*x[0]+p[1]*x[1]+p[2]*x[2],lim=.95/sq; for(int a=0;a<3;a++){ if(x[a]>lim)x[a]=lim; if(x[a]<-lim)x[a]=-lim; X[a][k]=x[a]; } xb=p[0]*x[0]+p[1]*x[1]+p[2]*x[2]; double xi[3]; int cl=0; for(int a=0;a<3;a++){xi[a]=x[a]-xb; if(fabs(xi[a])>lim)cl=1;} if(cl){double mx=0;for(int a=0;a<3;a++)if(fabs(xi[a])>mx)mx=fabs(xi[a]); for(int a=0;a<3;a++){xi[a]*=lim/mx;x[a]*=lim/mx;} xb*=lim/mx;}
   double dr[3]; for(int a=0;a<3;a++){dr[a]=0; for(int b=0;b<3;b++)dr[a]+=p[b]*A[b][a];} double Wo[3]={0},H=0,P=0; for(int sg=-1;sg<=1;sg+=2){ for(int pub=0;pub<2;pub++){ double q[3],s=0; for(int a=0;a<3;a++){ q[a]=p[a]*(1+sg*sq*xi[a])+dt*(dr[a]-(pub?0:p[a]*xi[a]*xb)); if(q[a]<0)q[a]=0; s+=q[a]; } for(int a=0;a<3;a++)q[a]/=s; double y1=asin(sqrt(q[0]>1?1:q[0])),rr=q[1]+q[2],y3=rr>1e-14?asin(sqrt(fmin(1,q[2]/rr))):z3,o[NF]; if(!pub){interp(y1,y3,3,o); for(int a=0;a<3;a++)Wo[a]+=.5*o[a];} else {interp(y1,y3,5,o); H+=.5*o[3]; P+=.5*o[4];} } }
   double V=0,pay=0; for(int a=0;a<3;a++){V+=p[a]*e[a]*e[a]; pay+=p[a]*(x[a]*e[a]-kap*fabs(x[a]));} 
   for(int a=0;a<3;a++){ double aw=0; for(int b=0;b<3;b++)aw+=A[a][b]*Wo[b]; /* own switching and own gain: x_a(e_a+D W_a)-kap|x_a| = eps x^2 */
     double own=x[a]*e[a]-kap*fabs(x[a]); for(int b=0;b<3;b++)own+=x[a]*M[a][b]*x[b]; if(own<0)own=0; if(own>eps*x[a]*x[a])own=eps*x[a]*x[a]; N[a][k]=Wo[a]+dt*(aw+own*.5); } N[3][k]=H+dt*V; N[4][k]=P+dt*pay; }
  for(int f=0;f<NF;f++){double*t=W[f];W[f]=N[f];N[f]=t;} if(st==steps-win-1)for(int f=0;f<NF;f++)prev[f]=W[f][ref]; }
 double r[NF]; for(int f=0;f<NF;f++)r[f]=(W[f][ref]-prev[f])/(win*dt); printf("kap %g nz %d dt %g eps %g mode %d: Gam %.5f %.5f %.5f  V/V0 %.5f  Pi(law) %.5f  innov V %.5f  nodes without consistent signs %ld of %d\n",kap,n,dt,eps,mode,r[0],r[1],r[2],r[3],r[4],1-r[4]*r[4]/2,bad,S);
 if(c>7){ for(int i=0;i<=n;i+=n/10)for(int j=0;j<=n;j+=n/10){int k=I(i,j); double p1=pow(sin(i*dz),2),f=pow(sin(j*dz),2); printf("%.3f %.3f %.3f | %8.3f %8.3f %8.3f | W2-W1 %.3f W2-W3 %.3f\n",p1,(1-p1)*(1-f),(1-p1)*f,X[0][k],X[1][k],X[2][k],W[1][k]-W[0][k],W[1][k]-W[2][k]);} } }
