// Numerical proposal only. Every proposed array is checked separately.
#pragma once
#include <algorithm>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <vector>
using namespace std;
using V=vector<double>;
double g(double t){return t<=0?1:1-t+t*log(t);}
double phi(double x){return exp(-x*x*.5)/sqrt(2*acos(-1.0));}
double Phi(double x){return .5*erfc(-x/sqrt(2));}
struct Penalty{
 double p,r,s,theta,price,cut;
 Penalty(double k,double t,double mu,double ratio=1):r(ratio),theta(t){
   s=1/(t*sqrt(k));
   double moment=exp(-t*sqrt(k)-k*log1p(-t/sqrt(k)));
   p=mu/moment;
   price=s*mu*r;
   cut=p*exp(-1/s);
 }
 V ax,ay;
 double operator()(double q)const{
   if(ax.empty())return q<=cut?0:q*(1+s*(log(q/p)-1))+s*cut;
   if(q<=0)return 0;
   int j=lower_bound(ax.begin()+1,ax.end(),q)-ax.begin();
   if(j==int(ax.size()))return ay.back()+8*(q-ax.back());
   return ay[j-1]+(ay[j]-ay[j-1])*(q-ax[j-1])/(ax[j]-ax[j-1]);
 }
};
struct Proposal{
 int M,K,T,J,z,r;
 double k,dx,dt,sig;
 V u,v,w,adjust;double dxL=0,dxH=0,ex=0;
 Penalty pen;
 Proposal(int k,int M,int T,double sig,double theta,double mu,double R=1):
 M(M),K(k),T(T),J(ceil(M*1.7)),z(J*2),r(J),k(k),dx(1./M),dt(1./T),sig(sig),u(z+6),v(u),w(u),pen(k,theta,mu,R){
  for(int i=0;i<=z+5;i++){
    double x=dx*(i-J);
    u[i]=v[i]=w[i]=x*Phi(x/sig)+sig*phi(x/sig);
  }
 }
 void op(const V& f,V& out,double t,double stepsize){

   // One point to the left and two to the right for the derivative.
   for(int i=0;i<=z;i++){
     double y=clamp(t-ex+(i-J)*dx*(i<=J?dxH:dxL),0.,1.);
     double a=g(y)/sqrt(k)*M;int n=floor(a);double b=a-n;
     double x0=-b*(1-b)*(2-b)/6,x1=(1+b)*(1-b)*(2-b)/2,x2=(1+b)*b*(2-b)/2,x3=-(1+b)*b*(1-b)/6;
     int h=i-n;
     double bef=h<2?f[0]:x0*f[h+1]+x1*f[h]+x2*f[h-1]+x3*f[h-2];
     double slope=(-2*f[max(i-1,0)]-3*f[i]+6*f[i+1]-f[i+2])/6;
     if(K<75){
       slope=f[i+1]-f[i];
       bef=h<1?f[0]:(1-b)*f[h]+b*f[h-1];
     }
     double q=k*(bef-f[i]+a*slope);
     out[i]=f[i]+stepsize*max(0.,pen(q)+adjust[i]);
   }
   for(int i=z+1;i<=z+5;i++)out[i]=out[z]+(i-z)*dx;
 }
 // Lower convex envelope, with slopes clipped to [0,1].
 void convex(V& f) {
    vector<int> stack;
    for(int i=0;i<=z;i++){
       f[i]=max({f[i],0.,(i-J)*dx});
       while(stack.size()>=2){
          int b=stack.back(), a=stack[stack.size()-2];
          if((f[b]-f[a])*(i-b)<(f[i]-f[b])*(b-a))break;
          stack.pop_back();
       }
       stack.push_back(i);
    }
    for(int t=1;t<int(stack.size());t++){
       int i=stack[t-1],j=stack[t];
       for(int l=i+1;l<j;l++){
           double m=((j-l)*f[i]+(l-i)*f[j])/(j-i);
           f[l]=m;
       }
    }
    for(int i=z-1;i>=0;i--)f[i]=min(f[i],f[i+1]);
    for(int i=1;i<=z;i++)f[i]=min(f[i],f[i-1]+dx);
    for(int i=z+1;i<=z+4;i++)f[i]=f[z]+(i-z)*dx;
 }
 void forward(double t0,double t1){
    int sub=max(1,int(ceil((t1-t0)*g(max(0.,t0-ex-1.7*dxH))*M*sqrt(k)*(pen.ax.empty()?2.25:4.5))));
    double tau=(t1-t0)/sub;
    for(int l=0;l<sub;l++){
      double t=t0+(l+.5)*tau;
      op(u,v,t,tau);op(v,w,t,tau);
      for(int i=0;i<=z+5;i++)u[i]=.5*(u[i]+w[i]);
    }
 }
};
