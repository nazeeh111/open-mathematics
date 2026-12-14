#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using I=int64_t;
using W=__int128;
constexpr I S=I(1)<<26, J=64, Q=I(1)<<20, P=I(1)<<32, D=I(1)<<55;
void check(bool b){if(!b)throw runtime_error("ODE");}
I power(I r,int m,bool up){
   I x=r*(D/P),y=D,z=up?D-1:0;
   while(m){
      if(m%2)y=I((W(x)*y+z)/D);
      x=I((W(x)*x+z)/D);
      m/=2;
   }
   return y;
}
struct Point{
    int k;
    I fraction,w;
    I step(I last,I a,I b)const{
       I u=((Q-fraction)*a+fraction*b+Q-1)/Q;
       return (Q*u+w*last+(Q+w)-1)/(Q+w);
    }
};
I upper(int M){
  int m=M-1,z=int(J*M);
  vector<Point> p(z+1);
  vector<I> f(z+1),g(z+1);
  for(int i=1;i<=z;i++){
     I x=llround(P*pow(double(i)/z,1./m));
     check(0<x&&x<=P);
     I l=i==z?P:max(I(0),x-2),u=min(P,x+2);
     check(W(power(l,m,true))*z<=W(i)*D);
     check(W(power(u,m,false))*z>=W(i)*D);
     I den=M*(P/Q);
     I lo=I(m)*i*l/den,hi=(I(m)*i*u+den-1)/den;
     p[i]={int(hi/Q),hi%Q,max(I(0),(J-i)*Q+lo)};
     check(p[i].k>=0&&p[i].k+1<=z&&p[i].w<=J*Q);
     f[i]=i*(S/J);
  }
  for(int d=1;d<M;d++){
    for(int i=1;i<=z;i++){
        auto a=p[i];
        g[i]=a.step(g[i-1],f[a.k],f[a.k+1]);
        check(g[i]>=0&&g[i]<=S*576);
    }
    swap(f,g);
  }
  return f[m*J];
}
int main(){
  for(int lo=2;lo<=575;){
      int hi=lo<50?lo:min(575,lo*103/100);
      cout<<lo<<" "<<hi<<" "<<upper(hi)<<endl;
      lo=hi+1;
  }
}
