/* For each kap, Gam: scan del in (2cGam, top): class A (F>2c to exit), B (F<2c before exit). Report number of A/B switches, touch data. */
#include <stdio.h>
#include <math.h>
typedef double R;
static R dawson(R x){ R h=.4,s=0; if(fabs(x)<4){R t=x;for(int n=0;n<200;n++){s+=t/(2*n+1);t*=x*x/(n+1);if(fabs(t)<1e-18)break;}return exp(-x*x)*s;} R i=1/(x*x);return .5/x*(1+.5*i*(1+1.5*i*(1+2.5*i*(1+3.5*i)))); }
static void f(R k,R G,const R*y,R*d){ R b=2/y[0]-k,P=G-y[2]/2; d[0]=y[1]; d[1]=2/(b*b)*(P*y[1]+y[0]*(1-y[0]/2)); d[2]=y[3]; d[3]=2/(b*b)*(P*y[3]+y[2]); }
static R Fmx; static int up,kpos; /* up: number of K upcrossings before end */
/* returns 0:A, 1:B ; end state y at exit or crossing */
static int cls(R k,R G,R de,R*y){ R c=1-k; y[0]=1;y[1]=0;y[2]=-de;y[3]=1; R p[4],a[4],b[4],cc[4],d[4],z[4]; Fmx=0;up=0;kpos=0; R Fp=2-k; int inc=0;
 for(int i=0;i<200000;i++){ R bb=2/y[0]-k,P=G+fabs(y[2])/2; R h=.01/(1+2*P/(bb*bb)); if(h*y[1]>.004)h=.004/y[1]; for(int j=0;j<4;j++)p[j]=y[j];
  f(k,G,y,a); for(int j=0;j<4;j++)z[j]=y[j]+h/2*a[j]; f(k,G,z,b); for(int j=0;j<4;j++)z[j]=y[j]+h/2*b[j]; f(k,G,z,cc); for(int j=0;j<4;j++)z[j]=y[j]+h*cc[j]; f(k,G,z,d); for(int j=0;j<4;j++)y[j]+=h/6*(a[j]+2*b[j]+2*cc[j]+d[j]);
  if(y[0]>=2||y[2]>=0){ R t=1; if(y[0]>=2)t=(2-p[0])/(y[0]-p[0]); if(y[2]>=0){R t2=-p[2]/(y[2]-p[2]); if(t2<t)t=t2;} for(int j=0;j<4;j++)y[j]=p[j]+t*(y[j]-p[j]); R F=(2/y[0]-k)*y[3]; if(F>Fmx)Fmx=F; return F<2*c; }
  R F=(2/y[0]-k)*y[3]; if(F>Fmx)Fmx=F; if(F>Fp+1e-13){ if(!inc&&i>0)up++; inc=1; if(i==0)kpos=1;} else if(F<Fp-1e-13)inc=0; Fp=F; if(F<2*c)return 1; } return 2; }
int main(){ R ks[]={.02,.1,.3,.5,.7,.8,.9,.97,.99}; for(int ik=0;ik<9;ik++){ R k=ks[ik],c=1-k,y[4]; int multi=0,upc=0,dl=0; R pPsi=1e9; int nonmono=0,zeros=0; R worst=0;
  for(R G=.02*c;G<6;G*=1.12){ int prev=0,sw=0; R lo=2*c*G,hi=0; for(int j=0;j<400;j++){ R de=2*c*G*(1+1e-9)*exp(j*.02)+ (j*j)*2e-4; int r=cls(k,G,de,y); if(r==2)printf("max steps\n"); if(r!=prev){sw++; if(sw==1)hi=de;} else if(!sw)lo=de; prev=r; }
    if(sw!=1){multi++;continue;} for(int i=0;i<60;i++){R md=(lo+hi)/2; if(cls(k,G,md,y))hi=md; else lo=md;}
    /* touch: from class B side the end state is where F<2c first */ int r=cls(k,G,hi,y); if(up>0)upc++; if(hi<=2*G)dl++; if(Fmx>2)worst=Fmx; R s=2/y[0]-1,eta=-y[2]/(2*c),Psi=s-2*G*dawson(eta); if(Psi>pPsi+1e-9)nonmono++; if((Psi>0)!=(pPsi>0))zeros++; pPsi=Psi; if(ik%4==0&&((int)(log(G/.02/c)/log(1.12)+.5))%6==0)printf("  k %.2f G/c %.4f del/2G %.5f s1 %.5f eta1 %.5f Psi %.5f Fmax %.4f\n",k,G/c,hi/2/G,s,eta,Psi,Fmx); }
  printf("kap %.2f: Gam with !=1 switch %d, K turned up before touch %d, del<=2Gam %d, Psi nonmonotone %d, zeros %d, Fmax>2: %.3f\n",k,multi,upc,dl,nonmono,zeros,worst); fflush(stdout);} }
