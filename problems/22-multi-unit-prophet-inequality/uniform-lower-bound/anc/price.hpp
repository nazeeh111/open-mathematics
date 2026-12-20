// Directed arithmetic for the jump envelope and convex conjugate.
#pragma once
#include <cstdint>
#include <vector>
#include <algorithm>
#include <stdexcept>
namespace spline {
using I=std::int64_t;
using W=__int128;
using Row=std::vector<I>;
constexpr I U=I(1)<<36, A=I(1)<<16, T=I(1)<<30;
inline void check(bool a,const char* why){if(!a)throw std::runtime_error(why);}
inline I up(W x,I denominator){
    check(x>=0&&denominator>0,"ceiling");
    W q=(x+denominator-1)/denominator;
    check(q<(W(1)<<62),"narrow");
    return I(q);
}
inline I down(W x,I denominator){return x>=0?I(x/denominator):-up(-x,denominator);}
inline I neglog(I x){  // lower bound *T on -log(x/T), T/2<=x<=T
    I y=(T-x)*T/(T+x);
    I v=y,total=0;
    for(int i=1;i<30;i+=2){
        total+=v/i;
        v=((v*y/T)*y)/T;
    }
    return 2*total;
}
inline I gupper(I x){
    if(x<=0)return T;
    if(x>=T)return 0;
    I y=x,w=0;
    while(y<T/2){y*=2;w+=neglog(T/2);}
    return T-x-I(W(w+neglog(y))*x/T);
}
// Bound E[(Z/k-num/den)_+] in units U by anchoring relative Poisson masses.
inline I gamma(int k,I num,I den){
    check(den>0&&0<=num&&num<=12*den,"threshold");
    I x=k*num;
    I j0=x/den;
    const I D=I(1)<<49;
    I last=std::max<I>(k+30,2*j0+20);
    W total=D,loss=(k>j0?W(k-j0)*(D+last):0);
    I c=D;
    for(I j=j0-1;j>=0;j--){
        c=I(W(c)*(j+1)*den/x);
        total+=c;
        if(j<k)loss+=W(k-j)*(c+last);
    }
    c=D;
    for(I j=j0+1;j<=last;j++){
        c=I(W(c)*x/(j*den));
        total+=c;
        if(j<k)loss+=W(k-j)*(c+last);
    }
    I ans=I((loss*U+total*k-1)/(total*k));
    check(ans<=2*U,"gamma");
    return ans;
}
struct Fee {
   int k;
   Row q,f;
   I cost;
   Fee(int k,const Row& raw,const Row& val):k(k){
      check(k>=1&&k<=4096,"gamma scale");
      check(raw.size()>=2&&raw.size()<=2048&&raw.size()==val.size(),"fee size");
      for(int i=0;i<int(raw.size());i++){
          I x=raw[i],y=val[i];
          check(0<=x&&x<=256*U&&y>=0&&y<=1024*U,"fee range");
          if(!i)check(x==0&&y==0,"origin");
          else check(x>q.back()&&y>=f.back(),"order");
          while(q.size()>1){
             int j=int(q.size())-1;
             if(W(y-f[j])*(q[j]-q[j-1])>W(f[j]-f[j-1])*(x-q[j]))break;
             q.pop_back();f.pop_back();
          }
          q.push_back(x); f.push_back(y);
      }
      W sum=0;
      for(int i=1;i<int(q.size());i++){
          I w=q[i]-q[i-1];
          sum+=W(w)*gamma(k,f[i]-f[i-1],w);
      }
      cost=up(sum,U);
   }
   I atOne()const{
      I ret=0;
      for(int i=0;i<int(q.size());i++)ret=std::max(ret,q[i]-f[i]);
      return ret;
   }
   I upper(I x)const{
      if(x<=0)return 0;
      auto hi=std::lower_bound(q.begin(),q.end(),x);
      check(hi!=q.end(),"fee extent");
      int j=int(hi-q.begin());
      return f[j-1]+up(W(x-q[j-1])*(f[j]-f[j-1]),q[j]-q[j-1]);
   }
};
} // namespace spline
