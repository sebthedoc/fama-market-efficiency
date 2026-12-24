/* Two-state fundamental +-sqrt2 switching at rate a/2 each way (a=1/4, so E mu_0 mu_t = 2 exp(-a t)),
   noise sd sqrt(h), rent vk per unit order. Backward induction in the public belief.
   Pure stage equilibria by Newton/damped iteration from several starts; the residual printed is the largest
   gain of either type over a deviation grid of 4001 orders on [-ORD,ORD] noise sd, against the conjectured prices.
   usage: ts2 h N vk NL NY out_policy  */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define ORD 14.0
#define NG 201
typedef double D;
static D h,s,eps,vk,M,lmax,dl,*lg,*Wp,*Wm; static int NL,NY; static D *y,*g0; /* y in sd units */
static D *IP,*Cp,*Cm; static D wy;
static D *PHI; /* NG x NY */
static D interp(const D*f,D x){ if(x<-lmax)x=-lmax; if(x>lmax)x=lmax; D t=(x+lmax)/dl; int i=(int)t; if(i>NL-2)i=NL-2; t-=i; if(i<1||i>NL-3)return f[i]*(1-t)+f[i+1]*t; return -t*(t-1)*(t-2)/6*f[i-1]+(t+1)*(t-1)*(t-2)/2*f[i]-(t+1)*t*(t-2)/2*f[i+1]+(t+1)*t*(t-1)/6*f[i+2]; }
static D trans(D L){D p=1/(1+exp(-L)); p=eps+(1-2*eps)*p; return log(p/(1-p));}
static void load(D l,D a,D b){ D d=a-b,m=(a+b)/2; for(int j=0;j<NY;j++){ D L=l+d*(y[j]-m); IP[j]=M*tanh(L/2); D lp=trans(L),wp=interp(Wp,lp),wm=interp(Wm,lp); Cp[j]=(1-eps)*wp+eps*wm; Cm[j]=(1-eps)*wm+eps*wp; } }
/* value and first two derivatives in x (sd units, x may have either sign) for type v */
static D U(int v,D x,D*d1,D*d2){ D q=0,q1=0,q2=0,c=0,c1=0,c2=0; const D*C=v>0?Cp:Cm; for(int j=0;j<NY;j++){ D u=y[j]-x; if(fabs(u)>7.5)continue; D f=wy*exp(-.5*u*u); D f1=f*u,f2=f*(u*u-1); q+=f*IP[j];q1+=f1*IP[j];q2+=f2*IP[j];c+=f*C[j];c1+=f1*C[j];c2+=f2*C[j]; }
 if(d1){ *d1=s*(v*M-q-x*q1)-s*vk*v+c1; *d2=s*(-2*q1-x*q2)+c2; } return s*x*(v*M-q)-s*vk*fabs(x)+c; }
static D gx[NG],GA=0,GW=0,PW=0,XW=0; static long BAD=0; static int NW=0;
static D br(int v,D*val,int*nloc,D*second){ static D u[NG]; const D*C=v>0?Cp:Cm; int kb=0; 
 for(int k=0;k<NG;k++){ D q=0,c=0; if(v>0){const D*F=PHI+k*NY; for(int j=0;j<NY;j++){q+=F[j]*IP[j];c+=F[j]*C[j];}} else {const D*F=PHI+k*NY; for(int j=0;j<NY;j++){q+=F[NY-1-j]*IP[j];c+=F[NY-1-j]*C[j];}} D x=v*gx[k]; u[k]=s*x*(v*M-q)-s*vk*gx[k]+c; if(u[k]>u[kb])kb=k; }
 int n=0; D sb=-1e300; for(int k=0;k<NG;k++){ int lm=(k==0||u[k]>=u[k-1])&&(k==NG-1||u[k]>=u[k+1]); if(lm){n++; if(k!=kb&&u[k]>sb)sb=u[k];} } if(nloc)*nloc=n; if(second)*second=u[kb]-sb;
 D lo=kb?gx[kb-1]:0,hi=kb<NG-1?gx[kb+1]:ORD,x=gx[kb],d1,d2; for(int it=0;it<40;it++){ U(v,v*x,&d1,&d2); d1*=v; if(d1>0)lo=x; else hi=x; D xn=x-d1/d2; if(!(d2<0)||xn<=lo||xn>=hi)xn=.5*(lo+hi); if(fabs(xn-x)<1e-13){x=xn;break;} x=xn; if(hi-lo<1e-14)break; }
 D f=U(v,v*x,0,0); D f0=U(v,0,0,0); if(f0>=f){f=f0;x=0;} *val=f; return v*x; }
static D resid(D l,D a,D b,D*x,D*yy){ D up,um; load(l,a,b); *x=br(1,&up,0,0); *yy=br(-1,&um,0,0); return fmax(up-U(1,a,0,0),um-U(-1,b,0,0)); }
static D solve(D l,D*A,D*B){ D a=*A,b=*B,x,yy,g=0,best=1e9,ba=a,bb=b,th=.6,pg=1e9; 
 for(int it=0;it<60;it++){ g=resid(l,a,b,&x,&yy); if(g<best){best=g;ba=a;bb=b;} if(g<1e-13)break; D r=fabs(x-a)+fabs(yy-b); if(r>pg*.9)th=fmax(.7*th,.02); pg=r;
   if(it%4==3){ /* Newton on F=(x-a,y-b) */ D e=1e-5,x1,y1,x2,y2; resid(l,a+e,b,&x1,&y1); resid(l,a,b-e,&x2,&y2); D f=x-a,k=yy-b; D j11=(x1-x)/e-1,j21=(y1-yy)/e,j12=-(x2-x)/e,j22=-(y2-yy)/e-1,dt=j11*j22-j12*j21; if(fabs(dt)>1e-3){ D da=-(j22*f-j12*k)/dt,db=-(-j21*f+j11*k)/dt; if(fabs(da)+fabs(db)<.5){ D na=fmax(0,a+da),nb=fmin(0,b+db),xx,y0; D gn=resid(l,na,nb,&xx,&y0); if(fabs(xx-na)+fabs(y0-nb)<r){a=na;b=nb;pg=1e9;continue;} } } }
   a+=th*(x-a); b+=th*(yy-b);} *A=ba;*B=bb; return best; }
int main(int c,char**v){ h=atof(v[1]); int N=atoi(v[2]); vk=atof(v[3]); NL=atoi(v[4]); NY=atoi(v[5]); FILE*fo=fopen(v[6],"w");
 M=sqrt(2.); s=sqrt(h); eps=.5*(1-exp(-.25*h)); lmax=log((1-eps)/eps)+1e-12; dl=2*lmax/(NL-1);
 lg=calloc(NL,8);Wp=calloc(NL,8);Wm=calloc(NL,8);y=calloc(NY,8);IP=calloc(NY,8);Cp=calloc(NY,8);Cm=calloc(NY,8);PHI=calloc((size_t)NG*NY,8);
 D *A=calloc(NL,8),*B=calloc(NL,8),*np=calloc(NL,8),*nm=calloc(NL,8),*RG=calloc(NL,8);
 for(int i=0;i<NL;i++){lg[i]=-lmax+dl*i;A[i]=.7;B[i]=-.7;} D R=ORD+7.5; for(int j=0;j<NY;j++)y[j]=-R+2*R*j/(NY-1); wy=2*R/(NY-1)/sqrt(2*M_PI);
 for(int k=0;k<NG;k++){gx[k]=ORD*k/(NG-1.);gx[k]=gx[k]*gx[k]/ORD;for(int j=0;j<NY;j++)PHI[k*NY+j]=wy*exp(-.5*(y[j]-gx[k])*(y[j]-gx[k]));}
 int c0=(NL-1)/2; D prev=0;
 for(int n=1;n<=N;n++){ D worst=0;int wi=c0,nb=0; for(int i=c0;i<NL;i++){ D l=lg[i],a=A[i],b=B[i],g; if(n==1&&i>c0){a=A[i-1];b=B[i-1];} g=solve(l,&a,&b);
   if(g>1e-10){ D a2=i>c0?A[i-1]:.3,b2=i>c0?B[i-1]:-.3,g2=solve(l,&a2,&b2); if(g2<g){g=g2;a=a2;b=b2;} for(int t=0;t<4&&g>1e-10;t++){a2=(t&1)?1.:0.;b2=(t&2)?-1.5:-.3;g2=solve(l,&a2,&b2);if(g2<g){g=g2;a=a2;b=b2;}} }
   load(l,a,b); D ua=U(1,a,0,0),ub=U(-1,b,0,0); int fine=(n==N||n<=5); int nv=fine?2000:70; for(int k=-nv;k<=nv;k++){D x=ORD*k/nv,q=U(1,x,0,0)-ua; if(q>g)g=q; if(q>GW&&x<0){GW=q;PW=1/(1+exp(-l));XW=x;NW=n;} q=U(-1,x,0,0)-ub; if(q>g)g=q; if(q>GW&&x>0){GW=q;PW=1/(1+exp(-l));XW=-x;NW=n;}} if(g>GA)GA=g; if(g>1e-7)BAD++;
   RG[i]=g; if(g>worst){worst=g;wi=i;} if(g>1e-7)nb++; A[i]=a;B[i]=b;np[i]=ua;nm[i]=ub; A[NL-1-i]=-b;B[NL-1-i]=-a;np[NL-1-i]=ub;nm[NL-1-i]=ua; }
  memcpy(Wp,np,8*NL);memcpy(Wm,nm,8*NL); D W0=.5*(Wp[c0]+Wm[c0]);
  if(n<=6||n%16==0||n==N)printf("h=%g n=%d avg=%.6f rate=%.6f worst=%.1e at p=%.4f nbad=%d/%d x0=%.4f\n",h,n,W0/(n*h),(W0-prev)/h,worst,1/(1+exp(-lg[wi])),nb,NL-c0,A[c0]/s); fflush(stdout); prev=W0;
  if(n<=6||n==N)for(int i=0;i<NL;i++)fprintf(fo,"%d %.8f %.8f %.8f %.10f %.10f %.3e\n",n,lg[i],A[i]/s,B[i]/s,Wp[i],Wm[i],i>=c0?RG[i]:RG[NL-1-i]);
 }
 if(c>8){ int KK=atoi(v[8]); D *w0=calloc(NL,8); /* least pure regret at chosen beliefs, two-sided, against current Wp,Wm */
  D ps[3]={.99,.996,.998}; for(int t=0;t<3;t++){ D l=log(ps[t]/(1-ps[t])),best=1e9,ba=0,bb=0; for(int i=0;i<=30;i++)for(int j=0;j<=60;j++){ D a=1.5*i/30,b=-4.*j/60; load(l,a,b); D ua=U(1,a,0,0),ub=U(-1,b,0,0),g=0; for(int k=-60;k<=60;k++){D x=ORD*k/60,q=U(1,x,0,0)-ua;if(q>g)g=q;q=U(-1,x,0,0)-ub;if(q>g)g=q;} if(g<best){best=g;ba=a;bb=b;} } printf("least two-sided regret over pure conjectures at p=%.3f: %.3e at (%.2f,%.2f) sd\n",ps[t],best,ba,bb); }
  D last=0; for(int n=1;n<=KK;n++){ for(int i=c0;i<NL;i++){ load(lg[i],A[i],B[i]); D m1=-1e300,m2=-1e300; for(int k=-112;k<=112;k++){ D x=ORD*k/112,q=U(1,x,0,0); if(q>m1)m1=q; q=U(-1,x,0,0); if(q>m2)m2=q;} D q=U(1,A[i],0,0); if(q>m1)m1=q; q=U(-1,B[i],0,0); if(q>m2)m2=q; np[i]=m1;nm[i]=m2;np[NL-1-i]=m2;nm[NL-1-i]=m1; } D W1=.5*(np[c0]+nm[c0]),W2=.5*(Wp[c0]+Wm[c0]); memcpy(Wp,np,8*NL);memcpy(Wm,nm,8*NL); if(n%16==0||n==KK)printf("dev n=%d best-reply rate against the frozen price rule %.6f\n",n,(W1-W2)/h); fflush(stdout);} }
 printf("ALLSTAGES two-sided check: max gain %.2e, bad nodes %ld of %d; largest wrong-side gain %.2e at p=%.4f order %.2f sd stage %d\n",GA,BAD,N*(NL-c0),GW,PW,XW,NW); fclose(fo); }
