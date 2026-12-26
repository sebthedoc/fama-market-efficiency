/* Own program for Table 2, written apart from engine.py: the clearing price is found by a search outward from the last price, not by the roots.
   args: file dt who after over wear call callover noloans restock(1: after leaving nobody is won any more) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static double D_,out_,U_,s_,q_,Pv_,C_;
static double h(double p){double u=p-1+s_;double L=q_*Pv_*u;if(L>C_)L=C_;return D_+out_+p*(u-U_)-L;}
static double bis(double a,double b){double fa=h(a);for(int i=0;i<50;i++){double m=(a+b)/2,f=h(m);if((f>0)==(fa>0)){a=m;fa=f;}else b=m;}return (a+b)/2;}
static int cmp(const void*a,const void*b){double x=*(double*)a-*(double*)b;return x<0?-1:x>0;}
int main(int c_,char**v_){
 FILE*f=fopen(v_[1],"r");double dt=atof(v_[2]),who=atof(v_[3]),after=atof(v_[4]),over=atof(v_[5]),wear=atof(v_[6]),call=atof(v_[7]),cover=atof(v_[8]);int nol=atoi(v_[9]),no=atoi(v_[10]);
 double T=60,tau=.02,d=.04,c=.015,z=.015,p[7];int K=(int)round(.02/dt),n=(int)round(T/dt);static double E[4000],bks[4000];
 int cR=0,cF=0,cH=0,cA=0,c10=0,deep=0,deepcalm=0,land=0,s1=0,nb=0,m=(int)round(1/12./.02);
 while(fscanf(f,"%lf%lf%lf%lf%lf%lf%lf",p,p+1,p+2,p+3,p+4,p+5,p+6)==7){
  double q=p[0],g=p[1],a=p[2],v=p[3],C0=p[4],mu=p[5],kap=p[6];if(nol){q=1e-6;C0=1e-6;}
  double B=.01,S=.99,P=1+v*B,Pv=P,U=P-1,s=0,D=fmin(q*P*U,C0),top=P,left=0,tc=-1,smax=0;int nE=0,done=0,steps=(int)fmax(1,round(over/dt));double eland=9;
  for(int i=0;i<n;i++){
   if(i%K==0)E[nE++]=P-1;
   if(P>top)top=P;double drop=1-P/top,I=g*B*S;
   if(no&&done)I=0;
   if(who>0&&(drop>after||done>0)&&done<steps){double x=1-pow(1-who,1./steps);U*=1-x;D*=1-x;B*=1-x;done++;if(done==steps)left=1;}
   double C=C0;if(call>0){if(drop>after&&tc<0)tc=i*dt;if(tc>=0){double r=cover>0?fmin(1,(i*dt-tc)/cover):1;C=C0*(1-call*r);}}
   double own=P*U-D,out=(a*own+c*P*U+(d+z)*D-d*U-v*I)*dt;
   B+=dt*(I-a*B);S-=dt*I;double w=fmax(-1,kap*(P-1))-s;s+=dt*mu*(w>0?w:w*wear);if(s>smax)smax=s;
   Pv+=(P-Pv)*dt/tau;
   D_=D;out_=out;U_=U;s_=s;q_=q;Pv_=Pv;C_=C;
   double lo=1-s,st=2e-4,best=-1;double pu=fmax(P,lo),pd=pu,fu=h(pu),fd=fu;
   for(int k=0;k<40000;k++){int hit=0;double r1=-1,r2=-1;
     double nu=pu+st;if(nu<8){double x=h(nu);if((x>0)!=(fu>0)){r1=bis(pu,nu);hit=1;}pu=nu;fu=x;}
     if(pd>lo){double nd=fmax(pd-st,lo);double x=h(nd);if((x>0)!=(fd>0)){r2=bis(nd,pd);hit=1;}pd=nd;fd=x;}
     if(hit){best=(r1<0)?r2:(r2<0)?r1:(fabs(r1-P)<fabs(r2-P)?r1:r2);break;}
     if(nu>=8&&pd<=lo)break; if(k>400&&st<2e-3)st=2e-3;}
   int bad=best<=0;double Un=0,Dn=0;if(!bad){Un=best-1+s;Dn=fmax(0,D+out+best*(Un-U));if(best*Un-Dn<0)bad=1;}
   if(bad){P=fmax(1-s,.01);U=0;D=0;Pv=P;}else{P=best;U=Un;D=Dn;}
   if(left==1){eland=P-1;left=2;}
  }
  int t=0;for(int i=0;i<nE;i++)if(E[i]>E[t])t=i;double tp=E[t];if(smax>=1)s1++;if(tp<.05)continue;
  int b=t;for(int i=t;i<nE;i++)if(E[i]<E[b])b=i;double low=E[b];int i1=0,i9=0;while(E[i1]<.1*tp)i1++;while(E[i9]<.9*tp)i9++;
  double mr=0,mf=0;for(int i=m;i<=t;i++)mr=fmax(mr,E[i]-E[i-m]);if(t<m)mr=tp;for(int i=t+m;i<=b;i++)mf=fmax(mf,E[i-m]-E[i]);if(b-t<m)mf=tp-low;
  int R=(i9-i1)*.02>=3&&mr<=.15*tp,F=mf>=.5*(tp-low);double bk=0;if(low<-.01){int x=b,y;while(x<nE&&E[x]<.9*low)x++;y=x;while(y<nE&&E[y]<.1*low)y++;bk=(y-x)*.02;}
  int dp=low<=-.1,H=dp&&bk>=3;cR+=R;cF+=F;cH+=H;deep+=dp;deepcalm+=dp&&R&&F;if(eland<=-.1)land++;
  if(R&&F&&H){cA++;bks[nb++]=bk;if(bk<=10)c10++;}
 }
 qsort(bks,nb,sizeof(double),cmp);
 printf("rise %4d fall %4d hole %4d all %4d in10y %4d middle %5.1f | .1 deep at any length %4d, with rise and fall %4d | s>=1 at some time %d\n",cR,cF,cH,cA,c10,nb?(bks[nb/2]+bks[(nb-1)/2])/2:0,deep,deepcalm,s1);}
