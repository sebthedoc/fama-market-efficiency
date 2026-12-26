/* Boom, break and bettors run through time. All numbers are invented.
   B share of believers, U their units, D debt = min(l*Pv*U,C), Pv the price lenders count (delay tau),
   x short units, w bettors' money, P=1+U-x. Trades clear at the new price. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef struct{double a,b0,b1,v,l,C,d,c,z,L,k,w0,om,q,tauc,tau,e0,ton,toff;}Par;
typedef struct{double breaks,runs,maxe,meane,alive,loss,wend,wloss,wgain,early,B,lateMax,ruin;}Out;
static double rnd(void){return rand()/(RAND_MAX+1.0);}
Out sim(Par p,double T,double dt,double B,double e,int trace){
  double U=e,Pv=1+e,D=fmin(p.l*Pv*U,p.C),x=0,w=p.w0,P=1+e,t=0,S=0,n=0;int hi=0;Out o={0};
  long N=(long)(T/dt);double lastout=-1;
  for(long j=0;j<N;j++){t+=dt;
    double er=P-1,b=p.b0+p.b1*(er>0?er:0),E=P*U-D;
    double f=(p.v*b*B*(1-B)-p.a*(E>0?E:0)+U*(p.d-p.c*P)-(p.d+p.z)*D)*dt;
    /* bettors: aim to hold the error at e0 with what their money allows */
    if(p.ton>0&&t<p.ton)w=p.w0;double want=(t<p.ton||(p.toff>0&&t>p.toff))?0:U-p.e0;double cap=p.L*(w>0?w:0);if(want<0)want=0;if(want>cap)want=cap;
    double dx=(want-x)*fmin(1,dt/p.tauc);double xn=x+dx;
    /* clearing: Pn*(Un-U)=min(l*Pv*Un,C)-D+f, Pn=1+Un-xn */
    double A=1-xn,lp=p.l*Pv,Un,br=0;
    double q=A-U-lp,r=-(A*U-D+f),di=q*q-4*r; /* Un^2+(A-U-lp)Un -(A U - D + f)=0 */
    if(di>=0){Un=(-q+sqrt(di))/2;}else Un=-1;
    if(Un>=0&&lp*Un>p.C){q=A-U;r=-(A*U-D+p.C+f);di=q*q-4*r;Un=di>=0?(-q+sqrt(di))/2:-1;}
    if(Un<=1e-9&&U>1e-6){br=1;}
    double Pn;
    if(br){Un=0;Pn=1-xn;if(Pn<.05)Pn=.05;double left=D+f*0-U*.5*(P+Pn);if(left>0)o.loss+=left;D=0;Un=0;}
    else{if(Un<0)Un=0;Pn=1+Un-xn;if(Pn<.05)Pn=.05;D=fmin(lp*Un,p.C);}
    double g=-x*(Pn-P)-dx*(Pn-Pn)+x*(p.d*(Pn-1)-p.k*Pn)*dt;
    w+=g-p.om*(w>0?w:0)*dt+p.q*dt; if(t>T/2){if(g<0)o.wloss-=g;else o.wgain+=g;}
    if(w<0){o.ruin+=1;w=0;}
    x=xn;U=Un;P=Pn;Pv+=(P-Pv)*(1-exp(-dt/p.tau));
    B+=B*(b*(1-B)-p.a)*dt; if(B<1e-7)B=1e-7;
    er=P-1; if(er>o.maxe)o.maxe=er;
    if(!hi&&er>.5*p.C/1.0&&p.l>0&&er>.45){hi=1;} if(hi&&er<.1){hi=0;if(t>T/2)o.breaks++;}
    if(t>T/2){S+=er*dt;n+=dt;if(er>o.lateMax)o.lateMax=er;}
    if(trace&&j%(long)(.25/dt)==0)printf("%.2f %.4f %.4f %.4f %.4f %.4f\n",t,er,B,w,x,D);
  }
  o.meane=S/n;o.B=B;o.wend=w;o.alive=(B>1e-3);return o;}
static void show(const char*s,Out o,double T){printf("%-58s breaks per 10 yr %5.2f  highest late %.3f ever %.3f  mean %.3f  bettors: end %.3f lost %.3f won %.3f ruined %d  lenders lost %.3f/yr  %s\n",s,o.breaks/(T/2)*10,o.lateMax,o.maxe,o.meane,o.wend,o.wloss/(T/2),o.wgain/(T/2),o.ruin>0,o.loss/T,o.alive?"lives":"dead");}
int main(int ac,char**av){
  Par d4={.152,.105,.669,.176,.895,1.089,.049,.018,.017,1,.005,0,0,0,.002,.004,.10,0,0};
  double T=300,dt=.0004;char s[200];
  if(ac>1&&av[1][0]=='a'){
    show("no bettors",sim(d4,T,dt,.5,.3,0),T);show("  half step",sim(d4,T,dt/2,.5,.3,0),T);
    double W[]={.05,.3,1},O[]={0,.01,.03,.1},TC[]={.002,.05,.5};
    for(int h=0;h<3;h++)for(int i=0;i<3;i++)for(int j=0;j<4;j++){Par p=d4;p.w0=W[i];p.om=O[j];p.tauc=TC[h];
      sprintf(s,"start money %.2f, drain %.2f a year, delay %.3f yr",W[i],O[j],TC[h]);show(s,sim(p,T,dt,.5,.3,0),T);fflush(stdout);}
  }
  if(ac>1&&av[1][0]=='b'){ /* bettors get new money every year */
    double Q[]={.001,.003,.01,.03},O[]={.03,.1,.3},TC[]={.002,.05,.5};
    for(int h=0;h<3;h++)for(int j=0;j<3;j++)for(int i=0;i<4;i++){Par p=d4;p.w0=Q[i]/O[j];p.q=Q[i];p.om=O[j];p.tauc=TC[h];
      sprintf(s,"new money %.3f a year, drain %.2f, delay %.3f yr",Q[i],O[j],TC[h]);show(s,sim(p,T,dt,.5,.3,0),T);fflush(stdout);}
  }
  if(ac>1&&av[1][0]=='c'){ /* no loans, belief too weak to last alone: do bettors' losses keep it alive? */
    srand(atoi(av[2]));int live=0,ref=0,N=atoi(av[3]);
    for(int i=0;i<N;i++){Par p={0};p.a=.05+.5*rnd();p.b0=p.a*(.3+.65*rnd());p.b1=p.a*(.5+4*rnd());p.v=.1+2*rnd();p.l=0;p.C=1e9;p.d=.02+.04*rnd();p.c=p.d;p.z=0;
      p.tau=.01;p.tauc=pow(10,-2+2*rnd());p.L=1+6*rnd();p.k=.005;p.om=.05+.3*rnd();p.e0=.02+.5*rnd();
      /* left side of (T), no loans */
      double best=0;for(double e=.001;e<20;e*=1.01){double N1=e*((1+e)+(p.c*(1+e)-p.d)/p.a);double F=(p.b0+p.b1*e)*(1-N1/p.v);if(F>best)best=F;}
      double rat=best/p.a;if(rat>=1||rat<.6){i--;continue;}
      ref++;for(int m=0;m<3;m++){Par r=p;r.q=p.v*(m==0?.005:m==1?.03:.1);r.w0=r.q/r.om;Out o=sim(r,60/p.a>400?400:60/p.a,.002,.5,.5,0);
        if(o.B>.02){live++;printf("LIVES ratio %.3f a %.3f b0 %.3f b1 %.3f v %.2f L %.2f e0 %.2f om %.2f delay %.3f q %.4f: B %.3f mean e %.3f max %.3f won %.4f lost %.4f\n",rat,p.a,p.b0,p.b1,p.v,p.L,p.e0,p.om,p.tauc,r.q,o.B,o.meane,o.lateMax,o.wgain,o.wloss);}}}
    printf("%d markets where belief dies alone, %d runs with bettors live\n",ref,live);
  }
  if(ac>1&&av[1][0]=='d'){ /* bettors with lasting, ample money come at a moment t0 of the cycle and leave after H years */
    double E0[]={.02,.05,.10,.15,.20},TC[]={.002,.05,.5};
    for(int h=0;h<3;h++)for(int i=0;i<5;i++){printf("bill e0 %.2f delay %.3f: least years they must stay, by moment of entry:",E0[i],TC[h]);
      for(int k=0;k<6;k++){Par p=d4;p.w0=1;p.e0=E0[i];p.k=p.d*E0[i]/(1+E0[i]);p.tauc=TC[h];p.ton=100+.7*k;double lo=0,hi=200;
        p.toff=p.ton+hi;Out o=sim(p,p.toff+150,dt,.5,.3,0);if(o.B>.01){printf("  never");continue;}
        for(int m=0;m<9;m++){double H=.5*(lo+hi);p.toff=p.ton+H;o=sim(p,p.toff+150,dt,.5,.3,0);if(o.B>.01)lo=H;else hi=H;}
        printf(" %6.1f",hi);}printf("\n");fflush(stdout);}
  }
  if(ac>1&&av[1][0]=='e'){ /* money that shrinks: which start money and drain end the breaks */
    double O[]={0,.03,.1,.2,.4},W[]={.01,.02,.05,.1,.3,1,3},TC[]={.002,.05,.5};
    for(int h=0;h<3;h++)for(int j=0;j<5;j++){printf("delay %.3f drain %.2f, by start money .01 .02 .05 .1 .3 1 3:",TC[h],O[j]);
      for(int i=0;i<7;i++){int live=0;double mx=0;for(int k=0;k<6;k++){Par p=d4;p.w0=W[i];p.om=O[j];p.tauc=TC[h];p.ton=100+.7*k;Out o=sim(p,400,dt,.5,.3,0);live+=o.B>.01;if(o.maxe>mx)mx=o.maxe;}printf(" %d/6 (%.2f)",live,mx);}printf("\n");fflush(stdout);}
  }
  if(ac>1&&av[1][0]=='f'){ /* other markets that live by boom and break: how long must bettors stay? */
    srand(atoi(av[2]));int got=0,tried=0;
    while(got<atoi(av[3])&&tried<20000){tried++;Par p=d4;p.a=.05+.3*rnd();p.b0=p.a*(.3+.65*rnd());p.b1=p.a*(1+6*rnd());p.v=.05+.5*rnd();p.l=.7+.25*rnd();p.C=.3+1.2*rnd();
      p.d=.02+.04*rnd();p.c=.03*rnd();p.z=.02*rnd();
      if(p.C<p.l*p.l*(1-p.l)/pow(2*p.l-1,2))continue;
      double th=1-(p.d+p.z)/p.a,best=0;for(double e=.002;e<5;e*=1.01){double P=1+e,N=(P+(p.c*P-p.d)/p.a)*e-th*fmin(p.l*P*e,p.C);double F=(p.b0+p.b1*e)*(1-N/p.v);if(F>best)best=F;}
      double rat=best/p.a;if(rat>=1||rat<.6)continue;
      double Tl=60/p.a+200;Out o=sim(p,Tl,dt,.5,.3,0);if(o.B<.01||o.breaks<5)continue;
      double per=Tl/2/o.breaks,eb=(1-p.l)/(2*p.l-1);got++;printf("ratio %.3f a %.3f b0/a %.2f l %.2f break at %.2f top %.2f period %5.1f yr |",rat,p.a,p.b0/p.a,p.l,eb,o.lateMax,per);
      p.ton=100;p.w0=1;double fr[]={.1,.5};
      for(int g=0;g<2;g++){p.e0=fr[g]*eb;p.k=p.d*p.e0/(1+p.e0);double lo=0,hi=400;p.toff=p.ton+hi;o=sim(p,p.toff+Tl,dt,.5,.3,0);
        if(o.B>.01){printf(" bill %.3f: never |",p.e0);continue;}
        for(int m=0;m<9;m++){double H=.5*(lo+hi);p.toff=p.ton+H;o=sim(p,p.toff+Tl,dt,.5,.3,0);if(o.B>.01)lo=H;else hi=H;}
        printf(" bill %.3f: %5.1f yr = %4.1f periods, %.1f/(a-b0) |",p.e0,hi,hi/per,hi*(p.a-p.b0));}
      printf("\n");fflush(stdout);}
    printf("%d of %d drawn\n",got,tried);
  }
  if(ac>1&&av[1][0]=='g'){ /* checks: half step; more money at drain .4 */
    for(int r=0;r<2;r++){Par p=d4;p.w0=1;p.e0=.05;p.k=p.d*.05/1.05;p.ton=100;double lo=0,hi=100,h=r?dt/2:dt;for(int m=0;m<10;m++){double H=.5*(lo+hi);p.toff=p.ton+H;if(sim(p,p.toff+150,h,.5,.3,0).B>.01)lo=H;else hi=H;}printf("step %.4f: stay %.1f\n",h,hi);}
    double W[]={3,10,30,100,300};for(int i=0;i<5;i++){int live=0;for(int k=0;k<6;k++){Par p=d4;p.w0=W[i];p.om=.4;p.ton=100+.7*k;live+=sim(p,400,dt,.5,.3,0).B>.01;}printf("drain .4 start money %.0f: lives %d/6\n",W[i],live);}
  }
  return 0;}
