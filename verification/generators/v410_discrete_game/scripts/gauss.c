/* Gaussian AR(1) fundamental, stationary N(0,V0), a=1/4, V0=2 (Sigma=1), N periods of length h, noise sd sqrt h, rent vk.
   Full tree over flow histories, pure strategies, no public signals: at every history the order function x(.) is a
   fixed point of "Bayes price and continuation values -> best reply". After convergence a second pass checks every
   node against a deviation grid that is not used in the solution. usage: gauss h N vk nv ny tol */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef double D;
static D h,s,vk,V0=2,a=.25; static int nv,ny,N; static D *v,*K,*y; static D wy;
#define NX 161
static D gx[NX],*PHI; static D gainroot=0,gainchild=0,TOL,errmax=0; static int VERIFY=0,itmax=0;
typedef struct Node{D*x; struct Node**ch; int init;}Node;
static Node*mk(int left){Node*n=calloc(1,sizeof(Node));n->x=calloc(nv,8);if(left>1)n->ch=calloc(ny,sizeof(Node*));return n;}
/* acc: 0 profit, 1 sum of E e^2, 2 sum lambda, 3 sum R, 4 sum lambda R (expectations given the node) */
static void stage(int left,Node*nd,const D*q,D*W,D*acc,int root){
  D*f=malloc(8*ny),*P=malloc(8*ny),*ph=malloc(8*nv*ny),*G=calloc((size_t)ny*nv,8),*qq=malloc(8*nv),*q2=malloc(8*nv);
  D*Wc=malloc(8*nv),*nx=malloc(8*nv),*A=malloc(8*(size_t)NX*nv),QQ[NX]; D (*ac)[5]=calloc(ny,sizeof(*ac));
  D mu=0; for(int i=0;i<nv;i++)mu+=q[i]*v[i];
  if(!nd->init){for(int i=0;i<nv;i++){D e=v[i]-mu;nd->x[i]=.6*s*(e>0?1:-1)*fmax(0,fabs(e)-vk);}nd->init=1;}
  D err=1,tol=root?TOL*s:TOL*.1*s; int it,maxit=root?60:80;
  for(it=0;it<maxit&&(err>tol);it++){
    for(int j=0;j<ny;j++){D F=0,g=0;for(int i=0;i<nv;i++){D u=(y[j]-nd->x[i])/s,e=exp(-.5*u*u)*q[i];ph[j*nv+i]=e;F+=e;g+=e*v[i];}f[j]=F;P[j]=g/F;}
    if(left>1)for(int j=0;j<ny;j++){
      if(root&&j>ny/2){for(int i=0;i<nv;i++)G[j*nv+i]=G[(ny-1-j)*nv+nv-1-i];for(int k=0;k<5;k++)ac[j][k]=ac[ny-1-j][k];continue;}
      for(int i=0;i<nv;i++)qq[i]=ph[j*nv+i]/f[j]; memset(q2,0,8*nv);
      for(int i=0;i<nv;i++){D w=qq[i];if(w>1e-18)for(int l=0;l<nv;l++)q2[l]+=w*K[i*nv+l];}
      if(!nd->ch[j])nd->ch[j]=mk(left-1); stage(left-1,nd->ch[j],q2,Wc,ac[j],0);
      for(int i=0;i<nv;i++){D t=0;for(int l=0;l<nv;l++)t+=K[i*nv+l]*Wc[l];G[j*nv+i]=t;} }
    for(int k=0;k<NX;k++){D t=0;for(int j=0;j<ny;j++)t+=PHI[k*ny+j]*P[j];QQ[k]=t;}
    if(left>1){memset(A,0,8*(size_t)NX*nv);for(int k=0;k<NX;k++)for(int j=0;j<ny;j++){D c=PHI[k*ny+j];if(c>1e-16)for(int i=0;i<nv;i++)A[k*nv+i]+=c*G[j*nv+i];}}
    err=0;
    for(int i=0;i<nv;i++){ int kb=0,kz=(NX-1)/2;D ub=-1e300;for(int k=0;k<NX;k++){D u=gx[k]*(v[i]-QQ[k])-vk*fabs(gx[k])+(left>1?A[k*nv+i]:0);if(u>ub){ub=u;kb=k;}}
      D x=gx[kb],st=gx[1]-gx[0]; int sg=kb>kz?1:kb<kz?-1:0;
      if(!sg){D c1=0,q0=0;for(int j=0;j<ny;j++){D u=y[j]/s,p=wy*exp(-.5*u*u);q0+=p*P[j];if(left>1)c1+=p*u/s*G[j*nv+i];}D b=v[i]-q0+c1;if(b>vk){sg=1;x=.25*st;}else if(b<-vk){sg=-1;x=-.25*st;}}
      if(sg){D lo=x-st,hi=x+st;if(sg>0)lo=fmax(lo,0);else hi=fmin(hi,0);
        for(int t=0;t<40;t++){D q0=0,q1=0,q3=0,c1=0,c2=0;for(int j=0;j<ny;j++){D u=(y[j]-x)/s;if(fabs(u)>8)continue;D p=wy*exp(-.5*u*u);q0+=p*P[j];q1+=p*u/s*P[j];q3+=p*(u*u-1)/(s*s)*P[j];if(left>1){c1+=p*u/s*G[j*nv+i];c2+=p*(u*u-1)/(s*s)*G[j*nv+i];}}
          D d1=v[i]-q0-x*q1-vk*sg+c1,d2=-2*q1-x*q3+c2;if(d1>0)lo=x;else hi=x;D xn=x-d1/d2;if(!(d2<0)||xn<=lo||xn>=hi)xn=.5*(lo+hi);if(fabs(xn-x)<1e-13*s){x=xn;break;}x=xn;}}
      else x=0;
      nx[i]=x;}
    D th=it<20?1:.5;for(int i=0;i<nv;i++){D e=q[i]>1e-9?fabs(nx[i]-nd->x[i]):0;if(e>err)err=e;nd->x[i]+=th*(nx[i]-nd->x[i]);} }
  if(it>itmax)itmax=it; if(VERIFY&&err/s>errmax)errmax=err/s;
  D pr=0,e2=0,c=0,R=0;
  for(int i=0;i<nv;i++){D x=nd->x[i],q0=0,ct=0;for(int j=0;j<ny;j++){D u=(y[j]-x)/s,p=wy*exp(-.5*u*u);q0+=p*P[j];if(left>1)ct+=p*G[j*nv+i];}
    W[i]=x*(v[i]-q0)-vk*fabs(x)+ct;pr+=q[i]*W[i];R+=q[i]*fabs(x);c+=q[i]*x*(v[i]-mu);}
  D lam=c/(s*s);R/=h;for(int k=0;k<5;k++)acc[k]=0;
  for(int j=0;j<ny;j++){D m2=0;for(int i=0;i<nv;i++)m2+=ph[j*nv+i]*(v[i]-P[j])*(v[i]-P[j]);e2+=wy*m2;if(left>1)for(int k=1;k<5;k++)acc[k]+=wy*f[j]*ac[j][k];}
  acc[0]=pr;acc[1]+=e2;acc[2]+=lam;acc[3]+=R;acc[4]+=lam*R;
  if(VERIFY){int M=root?6001:603,ds=root?1:3;D g=0,X=6.9*s,*pw=malloc(8*ny);
    for(int k=0;k<M;k++){D x=-X+2*X*k/(M-1),q0=0;for(int j=0;j<ny;j++){D u=(y[j]-x)/s;pw[j]=wy*exp(-.5*u*u);q0+=pw[j]*P[j];}
      for(int i=0;i<nv;i+=ds){if(q[i]<1e-9)continue;D ct=0;if(left>1)for(int j=0;j<ny;j++)ct+=pw[j]*G[j*nv+i];D u=x*(v[i]-q0)-vk*fabs(x)+ct-W[i];if(u>g)g=u;}}
    if(root)gainroot=g;else if(g>gainchild)gainchild=g;free(pw);}
  free(f);free(P);free(ph);free(G);free(qq);free(q2);free(Wc);free(nx);free(A);free(ac);}
int main(int c,char**ar){h=atof(ar[1]);N=atoi(ar[2]);vk=atof(ar[3]);nv=atoi(ar[4]);ny=atoi(ar[5]);TOL=atof(ar[6]);s=sqrt(h);
  v=malloc(8*nv);y=malloc(8*ny);K=malloc(8*nv*nv);PHI=malloc(8*NX*ny);D sv=sqrt(V0),rho=exp(-a*h),tau=sqrt(V0*(1-rho*rho));
  for(int i=0;i<nv;i++)v[i]=-4.8*sv+9.6*sv*i/(nv-1);D Y=13*s;for(int j=0;j<ny;j++)y[j]=-Y+2*Y*j/(ny-1);wy=2*Y/(ny-1)/s/sqrt(2*M_PI);
  for(int i=0;i<nv;i++){D t=0;for(int l=0;l<nv;l++){D u=(v[l]-rho*v[i])/tau;K[i*nv+l]=exp(-.5*u*u);t+=K[i*nv+l];}for(int l=0;l<nv;l++)K[i*nv+l]/=t;}
  for(int k=0;k<NX;k++){gx[k]=-7*s+14*s*k/(NX-1);for(int j=0;j<ny;j++){D u=(y[j]-gx[k])/s;PHI[k*ny+j]=wy*exp(-.5*u*u);}}
  D*q=malloc(8*nv),*W=malloc(8*nv),acc[5],t=0;for(int i=0;i<nv;i++){q[i]=exp(-.5*v[i]*v[i]/V0);t+=q[i];}for(int i=0;i<nv;i++)q[i]/=t;
  Node*r=mk(N);stage(N,r,q,W,acc,1);int its=itmax;VERIFY=1;stage(N,r,q,W,acc,1);
  printf("h=%g N=%d vk=%.5f nv=%d ny=%d Pi=%.6f Vbar=%.5f r=%.5f root_gain=%.1e child_gain=%.1e err=%.1e it=%d\n",h,N,vk,nv,ny,acc[0]/(N*h),acc[1]/N,(acc[4]/N)/((acc[2]/N)*(acc[3]/N)),gainroot,gainchild,errmax,its);
  printf(" x_1(v)/s at v/sd=0,.25,..,3:");for(int k=0;k<=12;k++){D z=k*.25*sv;int i=(int)((z-v[0])/(v[1]-v[0])+1e-9);D w=(z-v[i])/(v[1]-v[0]);printf(" %.4f",((1-w)*r->x[i]+w*r->x[i+1])/s);}puts("");}
