/* Exact Bayes filter of the discrete-time model for the reference error y:
   y' = y(1-a h) - phi(y) h - z + w,  dQ = phi(y) h + z,  z,w ~ N(0,h);  given dQ: y' = y(1-a h) - dQ + w.
   phi = sign(y) min(M(|y|-L)_+, N).  Accumulates per block: phihat, yhat, products and the relative Fisher information. */
#include <math.h>
#include <string.h>
static double ph(double y,double M,double L,double N){double r=fabs(y)-L;r=r>0?M*r:0;if(r>N)r=N;return copysign(r,y);}
void run(double a,double M,double L,double N,double h,double dx,int n,long burn,long per,int nblk,
         const double*z,const double*w,long nz,double*state,double*pi,double*acc,long k0){
  double x[4096],f[4096],q[4096],o[4096+400];int nw=n/2;double s=sqrt(h);int H=(int)ceil(7.5*s/dx);
  for(int i=0;i<n;i++){x[i]=(i-nw)*dx;f[i]=ph(x[i],M,L,N);}
  double y=*state;
  for(long k=0;k<nz;k++){
    long t=k0+k;long b=(t-burn)/per;
    if(t>=burn&&b<nblk){
      double p=0,e=0,c=0,ab=0,v=0,I=0;
      for(int i=0;i<n;i++){p+=pi[i]*f[i];e+=pi[i]*x[i];c+=pi[i]*x[i]*f[i];v+=pi[i]*x[i]*x[i];}
      for(int i=0;i<n;i++)ab+=pi[i]*fabs(f[i]-p);
      if(t%8==0)for(int i=0;i<n-1;i++){double m=sqrt(pi[i]*pi[i+1]);if(m>1e-14){double xm=.5*(x[i]+x[i+1]);
          double g=log(pi[i+1]/pi[i])/dx+.5*(f[i]+f[i+1])+a*xm;I+=m*g*g;}}
      double*A=acc+b*8;A[0]+=p*p;A[1]+=e*e;A[2]+=p*e;A[3]+=c;A[4]+=ab;A[5]+=v;A[6]+=I*8;A[7]+=1;
    }
    double fy=ph(y,M,L,N),dQ=fy*h+s*z[k];
    y=y*(1-a*h)-dQ+s*w[k];
    double mx=-1e300;for(int i=0;i<n;i++){q[i]=f[i]*dQ-.5*f[i]*f[i]*h;if(q[i]>mx)mx=q[i];}
    for(int i=0;i<n;i++)q[i]=pi[i]*exp(q[i]-mx);
    memset(o,0,sizeof(double)*(n+400));double*oo=o+200;
    double u=0;
    for(int j=0;j<n;j++){ if(q[j]<1e-18)continue;
      double m=x[j]*(1-a*h)-dQ;int ic=(int)lround(m/dx)+nw;double d0=(ic-nw)*dx-m;
      double r=exp(-d0*dx/h),g0=exp(-d0*d0/(2*h)),k1=exp(-dx*dx/(2*h)),k2=k1*k1;
      if(ic<-190||ic>n+190)continue;
      double S=g0,up=g0,dn=g0,fu=k1*r,fd=k1/r;double tmp[401];tmp[200]=g0;
      for(int t2=1;t2<=H;t2++){up*=fu;dn*=fd;fu*=k2;fd*=k2;tmp[200+t2]=up;tmp[200-t2]=dn;S+=up+dn;}
      double qj=q[j]/S;int lo=ic-H<0?0:ic-H,hi=ic+H>n-1?n-1:ic+H;
      for(int i=lo;i<=hi;i++)oo[i]+=qj*tmp[200+i-ic];}
    for(int i=0;i<n;i++)u+=oo[i];for(int i=0;i<n;i++)pi[i]=oo[i]/u;
  }
  *state=y;
}
