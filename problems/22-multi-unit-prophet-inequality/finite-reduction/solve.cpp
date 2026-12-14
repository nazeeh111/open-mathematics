#include "propose.hpp"
#include "verify.hpp"
#include <fstream>
using proof::I;
using proof::U;
using proof::Row;
using proof::W;
I rounded(double t){
  proof::check(std::isfinite(t)&&std::abs(t)<1e16,"numerical proposal");
  return std::llround(t);
}

Row propose(Proposal& p){
  auto f=p.u;
  p.convex(f);
  Row v(p.z+2);
  v[0]=max(I(0),rounded(f[0]*U*p.M));
  I prev=0;
  for(int i=1;i<=p.z;i++){
     I d=clamp(rounded((f[i]-f[i-1])*U*p.M),prev,U);
     v[i]=v[i-1]+d;
     prev=d;
  }
  v[p.z+1]=v[p.z]+U;
  I extra=max(I(0),p.J*U-v[p.z]);
  for(I& x:v)x+=extra;
  return v;
}
void build(int lo,int hi,int R,int T,double sig){
   Proposal p(lo,R,T,sig,1.45-.98/sqrt(lo),.055);
   Row x={0},y={0};
   for(double u=1e-6;u<=102;u*=1.05){
      x.push_back(llround(u*U));
      y.push_back(llround(p.pen(u)*U));
   }
   auto penalty=proof::Fee(lo,x,y);
   auto test=proof::Layer(R,p.J,lo,hi,penalty);
   test.start(propose(p));
   for(int i=0;i<T;i++){
      double t0=pow(double(i)/T,1.8),t1=pow(double(i+1)/T,1.8);
      p.forward(t0,t1);
      test.next(propose(p), rounded(t1*proof::T));
   }
   cout<<lo<<" "<<hi<<" "<<R<<" "<<T<<" "<<test.root()<<" "<<test.error
       <<" "<<penalty.cost<<" "<<test.bound()<<endl;
}
int main(){
   int next=5;
   for(int i=0;i<52;i++){
       int l,h,r,t,u;
       proof::check(bool(cin>>l>>h>>r>>t>>u),"data");
       proof::check(l==next&&l<=h&&h<=4095&&2*h<=3*l,"cover");
       proof::check(100<=r&&r<=250&&500<=t&&t<=1600&&10<=u&&u<=100,"mesh");
       build(l,h,r,t,u*.001);
       next=h+1;
   }
   cin>>ws;
   proof::check(cin.eof()&&next==4096,"intervals");
}
