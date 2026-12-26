/* Boom, break and bettors run through time. All numbers are invented.
   B share of believers, U their units, D debt = min(l*Pv*U,C), Pv the price lenders count (delay tau),
   x short units, w bettors' money, P=1+U-x. Trades clear at the new price. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef struct{double a,b0,b1,v,l,C,d,c,z,L,k,w0,om,q,tauc,tau,e0,ton,toff,sd,lam;}Par;
typedef struct{double breaks,runs,maxe,meane,alive,loss,wend,wloss,wgain,early,B,lateMax,ruin;}Out;
static double gate_e0,gate_eb,gate_sum;static int gate_n;
static double rnd(void){return rand()/(RAND_MAX+1.0);}
Out sim(Par p,double T,double dt,double B,double e,int trace){
  double U=e,Pv=1+e,D=fmin(p.l*Pv*U,p.C),x=0,w=p.w0,P=1+e,t=0,S=0,n=0;int hi=0;Out o={0};double u=0,Vh=1,la=0;
  long N=(long)(T/dt);double lastout=-1;
  for(long j=0;j<N;j++){t+=dt;
    double er=P-1,b=p.b0+p.b1*(er>0?er:0),E=P*U-D;
    double f=(p.v*b*B*(1-B)-p.a*(E>0?E:0)+U*(p.d-p.c*P)-(p.d+p.z)*D)*dt;
    /* bettors: aim to hold the error at e0 with what their money allows */
    if(p.ton>0&&t<p.ton)w=p.w0;double want=(t<p.ton||(p.toff>0&&t>p.toff))?0:U+u-(Vh*(1+p.e0)-1);if(p.lam>0){if(t<p.ton)Vh=1;else Vh+=p.lam*(P-Vh)*dt;}double cap=p.L*(w>0?w:0);if(want<0)want=0;if(want>cap)want=cap;
    double dx=(want-x)*fmin(1,dt/p.tauc);double xn=x+dx;
    /* clearing: Pn*(Un-U)=min(l*Pv*Un,C)-D+f, Pn=1+Un-xn */
    if(p.sd>0){double g1=sqrt(-2*log(rnd()+1e-300))*cos(6.2831853*rnd());u+=-4*u*dt+p.sd*sqrt(8*dt)*g1;}double A=1-xn+u,lp=p.l*Pv,Un,br=0;
    double q=A-U-lp,r=-(A*U-D+f),di=q*q-4*r; /* Un^2+(A-U-lp)Un -(A U - D + f)=0 */
    if(di>=0){Un=(-q+sqrt(di))/2;}else Un=-1;
    if(Un>=0&&lp*Un>p.C){q=A-U;r=-(A*U-D+p.C+f);di=q*q-4*r;Un=di>=0?(-q+sqrt(di))/2:-1;}
    if(Un<=1e-9&&U>1e-6){br=1;}
    double Pn;
    if(br){Un=0;Pn=1-xn+u;if(Pn<.05)Pn=.05;double left=D+f*0-U*.5*(P+Pn);if(left>0)o.loss+=left;D=0;Un=0;}
    else{if(Un<0)Un=0;Pn=1+Un-xn+u;if(Pn<.05)Pn=.05;D=fmin(lp*Un,p.C);}
    double g=-x*(Pn-P)-dx*(Pn-Pn)+x*(p.d*(Pn-1)-p.k*Pn)*dt;
    w+=g-p.om*(w>0?w:0)*dt+p.q*dt; if(t>T/2){if(g<0)o.wloss-=g;else o.wgain+=g;}
    if(w<0){o.ruin+=1;w=0;}
    x=xn;U=Un;P=Pn;Pv+=(P-Pv)*(1-exp(-dt/p.tau));
    B+=B*(b*(1-B)-p.a)*dt; if(B<1e-7)B=1e-7;
    er=P-1; if(er>o.maxe)o.maxe=er;
    if(!hi&&er>.5*p.C/1.0&&p.l>0&&er>.45){hi=1;} if(hi&&er<.1){hi=0;if(t>T/2)o.breaks++;}
    if(t>T/2){S+=er*dt;n+=dt;if(er>o.lateMax)o.lateMax=er;}
    if(trace==2){if(t>100){for(double q=.02;q<.14;q+=.01)if(la<q&&er>=q)printf("%.2f:%.2f ",q,t);if(la>=.1&&er<.02)printf("| %.2f broken\n",t);}la=er;}
    if(trace==3&&t>100){static double t0=-1;if(er<.2*gate_e0)t0=0;if(t0==0&&er>=gate_e0)t0=t;if(t0>0&&er>=gate_eb){gate_sum+=t-t0;gate_n++;t0=-1;}}
    if(trace==1&&j%(long)(.25/dt)==0)printf("%.2f %.4f %.4f %.4f %.4f %.4f\n",t,er,B,w,x,D);
  }
  o.meane=S/n;o.B=B;o.wend=w;o.alive=(B>1e-3);return o;}
static void show(const char*s,Out o,double T){printf("%-58s breaks per 10 yr %5.2f  highest late %.3f ever %.3f  mean %.3f  bettors: end %.3f lost %.3f won %.3f ruined %d  lenders lost %.3f/yr  %s\n",s,o.breaks/(T/2)*10,o.lateMax,o.maxe,o.meane,o.wend,o.wloss/(T/2),o.wgain/(T/2),o.ruin>0,o.loss/T,o.alive?"lives":"dead");}

/* share of tries in which boom and break is over 150 years after bettors, who came at about 100, left again */
/* no bettors: mean time a rise needs from e0 to the height eb where the price breaks away; period */
static double ends(Par p,double stay,int tries){int k=0;for(int i=0;i<tries;i++){Par q=p;q.ton=100+4.2*i/tries;q.toff=q.ton+stay;srand(77+i);if(sim(q,q.toff+150,.0004,.5,.3,0).B<.01)k++;}return (double)k/tries;}
int main(int ac,char**av){
  Par d4={.152,.105,.669,.176,.895,1.089,.049,.018,.017,1,.005,1,0,0,.002,.004,.10,0,0,0,0};
  char m=av[1][0];
  double E0[]={.02,.04,.06,.08,.10,.12,.15,.2};
  if(m=='t'){Par p=d4;p.w0=0;p.ton=1e9;sim(p,114,.0004,.5,.3,2);printf("\n");return 0;}
  if(m=='d'){double W[]={.03,.1,1};double tc[]={.01,.03,.1,.2,.3,.4,.5,.7,1,1.5,2,3,5};int nt=13;int w=atoi(av[2]);
    for(int i=0;i<8;i++){Par p=d4;p.w0=W[w];p.e0=E0[i];p.k=p.d*E0[i]/(1+E0[i]);printf("money %.2f bill %.2f |",W[w],E0[i]);
      for(int j=0;j<nt;j++){p.tauc=tc[j];printf(" %.2f:%.1f",tc[j],ends(p,60,6));}printf("\n");fflush(stdout);}}
  if(m=='n'){double sd[]={0,.01,.02,.04,.08};double tc[]={.002,.1,.3,.5};
    for(int a=0;a<5;a++){Par z=d4;z.sd=sd[a];z.w0=0;z.ton=1e9;srand(5);Out o=sim(z,300,.0004,.5,.3,0);printf("noise %.2f: alone B %.2f top %.2f |",sd[a],o.B,o.lateMax);
      for(int b=0;b<4;b++)for(int c=0;c<2;c++){Par p=d4;p.sd=sd[a];p.tauc=tc[b];p.w0=c?1:.1;p.e0=.05;p.k=p.d*.05/1.05;printf(" delay %.3f money %.1f: %.2f",tc[b],p.w0,ends(p,60,8));}printf("\n");fflush(stdout);}}
  if(m=='l'){double lam[]={0,.005,.01,.02,.03,.05,.1,.3,1};
    for(int b=0;b<2;b++)for(int a=0;a<9;a++){Par p=d4;p.lam=lam[a];p.tauc=b?.1:.002;p.w0=.3;p.e0=.05;p.k=p.d*.05/1.05;printf("believe the price at rate %.3f a year, delay %.3f: stay 20 %.2f, 60 %.2f, 200 %.2f\n",lam[a],p.tauc,ends(p,20,8),ends(p,60,8),ends(p,200,8));fflush(stdout);}}
  if(m=='x'){ /* border in delay against the time from bill to break */
    int N=atoi(av[2]),got=0;double fr[]={.15,.3,.5,.7,.85};unsigned seed=atoi(av[3]);
    unsigned st=seed;
    for(int tr=0;got<N&&tr<5000;tr++){Par p=d4;srand(st+=7919);
      if(tr>0||seed!=1){p.a=.05+.3*rnd();p.b0=p.a*(.3+.65*rnd());p.b1=p.a*(1+6*rnd());p.v=.05+.5*rnd();p.l=.7+.25*rnd();p.C=.3+1.2*rnd();p.d=.02+.04*rnd();p.c=.03*rnd();p.z=.02*rnd();}
      if(p.C<p.l*p.l*(1-p.l)/pow(2*p.l-1,2))continue;
      double th=1-(p.d+p.z)/p.a,best=0;for(double e=.002;e<5;e*=1.01){double P=1+e,Nn=(P+(p.c*P-p.d)/p.a)*e-th*fmin(p.l*P*e,p.C);double F=(p.b0+p.b1*e)*(1-Nn/p.v);if(F>best)best=F;}
      if(best/p.a>=1||best/p.a<.6)continue;
      Par z=p;z.w0=0;z.ton=1e9;Out o=sim(z,60/p.a+200,.0004,.5,.3,0);if(o.B<.01||o.breaks<5)continue;
      double eb=(1-p.l)/(2*p.l-1);got++;printf("a %.2f l %.2f eb %.3f |",p.a,p.l,eb);
      for(int f=0;f<5;f++){p.e0=fr[f]*eb;p.k=p.d*p.e0/(1+p.e0);p.w0=.1;gate_e0=p.e0;gate_eb=.97*eb;gate_sum=0;gate_n=0;sim(z,220,.0004,.5,.3,3);double G=gate_n?gate_sum/gate_n:-1;
        double lo=.01,hi=20;double stay=4/(p.a-p.b0);if(stay>200)stay=200;p.tauc=lo;if(ends(p,stay,3)<1){printf(" %.2f: G %.2f none |",fr[f],G);continue;}
        for(int q=0;q<8;q++){p.tauc=sqrt(lo*hi);if(ends(p,stay,3)>=1)lo=p.tauc;else hi=p.tauc;}
        printf(" %.2f: G %.2f border %.2f (%.1f) |",fr[f],G,lo,lo/G);}
      printf("\n");fflush(stdout);}}
  if(m=='y'){ /* random markets: does quick help work and slow help fail? */
    int N=atoi(av[2]),got=0;unsigned st=atoi(av[3])*1000003u;double tc[]={.002,.01,.03,.1,.3,1,3};double W[]={.1,1};double fr[]={.5,1.5};
    for(int tr=0;got<N&&tr<5000;tr++){Par p=d4;srand(st+=7919);
      p.a=.05+.3*rnd();p.b0=p.a*(.3+.65*rnd());p.b1=p.a*(1+6*rnd());p.v=.05+.5*rnd();p.l=.7+.25*rnd();p.C=.3+1.2*rnd();p.d=.02+.04*rnd();p.c=.03*rnd();p.z=.02*rnd();
      if(p.C<p.l*p.l*(1-p.l)/pow(2*p.l-1,2))continue;
      double th=1-(p.d+p.z)/p.a,best=0;for(double e=.002;e<5;e*=1.01){double P=1+e,Nn=(P+(p.c*P-p.d)/p.a)*e-th*fmin(p.l*P*e,p.C);double F=(p.b0+p.b1*e)*(1-Nn/p.v);if(F>best)best=F;}
      if(best/p.a>=1||best/p.a<.6)continue;
      Par z=p;z.w0=0;z.ton=1e9;Out o=sim(z,60/p.a+200,.0004,.5,.3,0);if(o.B<.01||o.breaks<5)continue;
      double eb=(1-p.l)/(2*p.l-1);got++;
      for(int w=0;w<2;w++)for(int f=0;f<2;f++){p.w0=W[w];p.e0=fr[f]*eb;p.k=p.d*p.e0/(1+p.e0);double stay=fmin(200,4/(p.a-p.b0));printf("M %.1f %.1f %.3f",W[w],fr[f],eb);
        for(int j=0;j<7;j++){p.tauc=tc[j];printf(" %.2f",ends(p,stay,3));}printf("\n");}
      fflush(stdout);}}
  if(m=='h'){double E1[]={.25,.3,.4,.5,.6,.7};for(int i=0;i<6;i++){Par p=d4;p.e0=E1[i];p.k=p.d*E1[i]/(1+E1[i]);p.tauc=.002;p.w0=1;printf("bettors take 1+%.2f times the value for right: ended %.2f\n",E1[i],ends(p,60,6));}}
  return 0;}
