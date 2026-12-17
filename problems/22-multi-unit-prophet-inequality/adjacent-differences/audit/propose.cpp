// Numerical proposal only. No floating point output is taken as a bound.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cmath>
#include <algorithm>
#include <numeric>
#include <iomanip>
#include <iostream>
using namespace std;
using V=vector<double>;
const double scale=1.e14;
double inverse(double a,double b,double x){ // lower and upper cdf
 if(a<1.e-18)return 0;
 if(b<1.e-18)return 50;
 for(int i=0;i<10;i++){
   double z=exp(-x),den=x*z;
   double err=(a>.4 ? (1+x)*z-b : a+expm1(-x)+x*z)/max(1.e-30,den);
   if(abs(err)<1.e-13*(1+x))return x+err;
   x+=max(-.75*x,min(1.5,err));
 }
 if(!(x>=0&&x<55))abort();
 return x;
}
int main(int argc,char**argv){
 if(argc<3)return 2;
 int n=atoi(argv[1]),iter=argc>3?atoi(argv[3]):65;
 V t(n+1),a(n),b(n),u(n+1),v(n+1),d(n+1),f(n+1),q(n+1);
 V H(n+1),I(n+1),S(n+1),T(n+1),w(n+1),p(n+1),m(n),l(n),B(2*n);
 for(int i=0;i<=n;i++)t[i]=(double)i*i/n/n;
 for(int i=0;i<n;i++){
    double y=(t[i]+t[i+1])/2;
    a[i]=min(50.,-log(y)+1.5*(1-y));
    b[i]=a[i]+1+2*(1-y);
 }
 for(int step=0;step<=iter;step++){
    u[0]=v[0]=1.;w[n]=0;p[n]=1.;
    for(int i=0;i<n;i++){
       double h=t[i+1]-t[i];
       double a0=a[i]*h*.5,b0=b[i]*h*.5;
       u[i+1]=(1-a0)/(1+a0)*u[i];
       v[i+1]=((1-b0)*v[i]+b0*(u[i+1]+u[i]))/(1+b0);
       d[i+1]=d[i]+h*(u[i]+u[i+1])*.5;
       f[i+1]=f[i]+h*(v[i]+v[i+1]-u[i]-u[i+1])*.5;
    }
    for(int i=n-1;i>=0;i--){
       double h=t[i+1]-t[i];
       double a0=a[i]*h*.5,b0=b[i]*h*.5;
       p[i]=(1-b0)/(1+b0)*p[i+1];
       w[i]=((1-a0)*w[i+1]+b0*(p[i+1]+p[i]))/(1+a0);
       m[i]=h*(w[i]+w[i+1])*.5;l[i]=h*(p[i]+p[i+1])*.5;
       S[i]=S[i+1]+m[i];T[i]=T[i+1]+l[i];
    }
    for(int i=0;i<n;i++){H[i+1]=H[i]+m[i];I[i+1]=I[i]+l[i];}
    double beta=H[n]+I[n];
    double err=0;
    double ma=0, mb=0;
    for(int i=0,j=0,r=0;i<n;i++){
       double df=(f[i]+f[i+1])*.5;
       while(j<n-1&&d[j+1]<df)j++;
       double theta=(df-d[j])/(d[j+1]-d[j]);
       double bb=inverse((T[i]-.5*l[i]+S[j+1]+(1-theta)*m[j])/beta,(I[i]+.5*l[i]+H[j]+theta*m[j])/beta,b[i]);
       double dd=.5*(d[i]+d[i+1]);
       while(r<n&&f[r+1]<dd)r++;
       double delta=r==n?0:(dd-f[r])/(f[r+1]-f[r]);
       double aa=inverse((S[i]-.5*m[i]+T[r]-(r==n?0:delta*l[r]))/beta,(H[i]+.5*m[i]+I[r]+(r==n?0:delta*l[r]))/beta,a[i]);
       ma=max(ma,abs(aa-a[i]));mb=max(mb,abs(bb-b[i]));
       err+=m[i]*abs(aa-a[i])+l[i]*abs(bb-b[i]);
       if(step<iter){
          a[i]+=.4*(aa-a[i]);b[i]+=.4*(bb-b[i]);
       }
    }
    if(step%10==0||step==iter)fprintf(stderr,"step %d: beta %.15g residual %.5g %.3g %.3g %.6g %.6g\n",step,beta,err,ma,mb,a[0],b[0]);
 }
 // Header, rates, then left/right price proposals, tangents.
 FILE* fp=fopen(argv[2],"w");if(!fp)return 3;
 fprintf(fp,"%d\n",n);
 for(int i=0;i<n;i++)fprintf(fp,"%lld %lld\n",llround(a[i]*scale),llround(b[i]*scale));
 for(int i=0;i<=n;i++)fprintf(fp,"%lld %lld %lld %lld\n",llround(d[i]*scale),llround(f[i]*scale),llround(u[i]*scale),llround(v[i]*scale));
 fclose(fp);
 vector<int> order(2*n);
 iota(order.begin(),order.end(),0);
 auto rate=[&](int j){return j<n?a[j]:b[j-n];};
 auto mass=[&](int j){return j<n?m[j]:l[j-n];};
 sort(order.begin(),order.end(),[&](int x,int y){return rate(x)<rate(y);});
 double beta=H[n]+I[n],best=beta,loc=0;
 long double z=0,s=beta;
 for(int i:order){
   z+=mass(i)*rate(i);s-=mass(i);
   double lo=0,hi=52;
   for(int j=0;j<46;j++){double t=.5*(lo+hi);if(beta*(1+t)*exp(-t)>s)lo=t;else hi=t;}
   if(lo<=.00001)continue;
   double den=-2*expm1(-lo)-lo*exp(-lo),x=(z+s*lo)/den;
   if(x<best){best=x;loc=lo;}
 }
 fprintf(stderr,"lower %.15g gap %.8g at %.4g\n",best,beta-best,loc);
}
