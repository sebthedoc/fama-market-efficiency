/* Many small correctors who HOLD what they buy; exponential utility; normal news; linear equilibrium on [0,H].
 dmu=-a mu dt+sqrt(S)dW, dQ=T y dt+dB (sigma=1), p=E[mu|Q], e=mu-p. A person has one unit of capacity:
 dG=(y e-y^2/2-k)dt+n sqrt(S)dW, dn=y dt, risk aversion g (= aversion per person x stake). u=n-nh, nh public estimate.
 Forward: filter P=cov(e,u). Backward: risk-sensitive Riccati M, state (e,u,nh,own n); y=e+M_n.s. Damped sweeps.
 usage: hold g T a S H steps damp maxit ; prints V, offer k* (certainty equivalent per time, middle 20%), V/(2k*) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef double M4[4][4];
static double a,S,T,g;
static void dP(const double*P,const double*q,double*o){double g1=T*(q[0]*P[0]+q[1]*P[1]),g2=T*(q[0]*P[1]+q[1]*P[2]);
 o[0]=S-2*a*P[0]-g1*g1;o[1]=-a*P[1]+g1/T-g1*g2;o[2]=2*g2/T-g2*g2;}
static void dM(M4 M,const double*P,const double*q,M4 R,double*tr){
 double A=q[0],B=q[1],C=q[2],g1=T*(A*P[0]+B*P[1]),g2=T*(A*P[1]+B*P[2]);
 double F[4][4]={{-a-g1*T*A,-g1*T*B,0,0},{A-g2*T*A,B-g2*T*B,0,0},{g2*T*A,g2*T*B,C,0},{0,0,0,0}};
 double D[4][2]={{sqrt(S),-g1},{0,-g2},{0,g2},{0,0}};double K[2][4]={{0}},h[4],MF[4][4]={{0}};
 for(int j=0;j<4;j++){h[j]=M[3][j]+(j==0);for(int i=0;i<4;i++){K[0][j]+=D[i][0]*M[i][j];K[1][j]+=D[i][1]*M[i][j];for(int l=0;l<4;l++)MF[i][j]+=M[i][l]*F[l][j];}}
 *tr=0;for(int i=0;i<4;i++)*tr+=.5*(K[0][i]*D[i][0]+K[1][i]*D[i][1]);
 K[0][3]+=sqrt(S);
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)R[i][j]=MF[i][j]+MF[j][i]+h[i]*h[j]-g*(K[0][i]*K[0][j]+K[1][i]*K[1][j]);}
int main(int c,char**v){g=atof(v[1]);T=atof(v[2]);a=atof(v[3]);S=atof(v[4]);double H=atof(v[5]);int n=atoi(v[6]);double damp=atof(v[7]);int it=atoi(v[8]);
 double (*P)[3]=calloc(n+1,24),(*q)[3]=calloc(n+1,24),*tr=calloc(n+1,8),dt=H/n,diff=0;int r;
 for(int i=0;i<=n;i++)q[i][0]=1;
 P[0][0]=(sqrt(a*a+T*T*S)-a)/(T*T);
 for(r=0;r<it;r++){
  for(int i=0;i<n;i++){double m[3],k1[3],k2[3],k3[3],k4[3],x[3];for(int j=0;j<3;j++)m[j]=.5*(q[i][j]+q[i+1][j]);
   dP(P[i],q[i],k1);for(int j=0;j<3;j++)x[j]=P[i][j]+dt/2*k1[j];dP(x,m,k2);for(int j=0;j<3;j++)x[j]=P[i][j]+dt/2*k2[j];dP(x,m,k3);
   for(int j=0;j<3;j++)x[j]=P[i][j]+dt*k3[j];dP(x,q[i+1],k4);for(int j=0;j<3;j++)P[i+1][j]=P[i][j]+dt/6*(k1[j]+2*k2[j]+2*k3[j]+k4[j]);}
  M4 M={{0}},k1,k2,k3,k4,X;double t;diff=0;
  for(int i=n;i>=0;i--){dM(M,P[i],q[i],k1,&t);tr[i]=t;
   double w[3]={1+M[3][0],M[3][1],M[3][2]+M[3][3]};w[1]+=M[3][3];
   for(int j=0;j<3;j++){double d=fabs(w[j]-q[i][j]);if(!(d<=diff))diff=d;}
   double old[3];memcpy(old,q[i],24);
   if(i>0){double pm[3],qm[3];for(int j=0;j<3;j++){pm[j]=.5*(P[i][j]+P[i-1][j]);qm[j]=.5*(q[i][j]+q[i-1][j]);}
    #define L(K,f) for(int x_=0;x_<4;x_++)for(int y_=0;y_<4;y_++)X[x_][y_]=M[x_][y_]+(f)*K[x_][y_];
    L(k1,dt/2)dM(X,pm,qm,k2,&t);L(k2,dt/2)dM(X,pm,qm,k3,&t);L(k3,dt)dM(X,P[i-1],q[i-1],k4,&t);
    for(int x=0;x<4;x++)for(int y=0;y<4;y++)M[x][y]+=dt/6*(k1[x][y]+2*k2[x][y]+2*k3[x][y]+k4[x][y]);}
   for(int j=0;j<3;j++)q[i][j]=old[j]+damp*(w[j]-old[j]);}
  if(!isfinite(diff)||diff<1e-9)break;}
 int i0=.4*n,i1=.6*n,i=n/2;double V=0,k=0;for(int j=i0;j<i1;j++){V+=P[j][0];k+=tr[j];}V/=i1-i0;k/=i1-i0;
 printf("g=%-7g T=%-5g a=%-4g S=%g H=%g | V %.5f k* %.5f V/2k* %.4f | corr %.3f Eu2 %.4g ABC %.3f %.3f %.3f | V(.4H,.6H) %.5f %.5f k(.4,.6) %.5f %.5f | res %.0e it %d\n",g,T,a,S,H,V,k,V/2/k,P[i][1]/sqrt(P[i][0]*P[i][2]),P[i][2],q[i][0],q[i][1],q[i][2],P[i0][0],P[i1][0],tr[i0],tr[i1],diff,r);
}
