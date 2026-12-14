// Integer verifier for an interval of capacities. No floating point in the acceptance test.
#pragma once
#include <cstdint>
#include <vector>
#include <algorithm>
#include <stdexcept>
namespace proof {
using I=std::int64_t;
using W=__int128;
using Row=std::vector<I>;
constexpr I U=I(1)<<36, A=I(1)<<18, T=I(1)<<30, B=I(1)<<23;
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
    if(x==0)return T;
    I y=x,w=0;
    while(y<T/2){y*=2;w+=neglog(T/2);}
    return T-x-I(W(w+neglog(y))*x/T);
}
inline I shift(int k,int R,I t) {
    W p=W(gupper(t))*R*A;
    I a=0,b=I(R)*A;
    while(a+1<b){
        I c=(a+b)/2;
        if(W(c)*c*k*T*T>=p*p)b=c;else a=c;
    }
    return b;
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
   I upper(I x)const{
      if(x<=0)return 0;
      auto hi=std::lower_bound(q.begin(),q.end(),x);
      check(hi!=q.end(),"fee extent");
      int j=int(hi-q.begin());
      return f[j-1]+up(W(x-q[j-1])*(f[j]-f[j-1]),q[j]-q[j-1]);
   }
};
struct Poly{
    I p,q,r;
    Poly(I l,I m,I h):p(l+m),q(2*(m-l)),r(l-2*m+h){}
    // Twice the Bernstein coefficients on a subinterval with endpoints l/A,h/A,
    // times A^2. Add d/A times the derivative in grid coordinates.
    W coefficient(I l,I h,I d=0)const{
       return W(p)*A*A+W(q)*(l+h+2*d)*(A/2)+W(r)*(l*h+(l+h)*d);
    }
};
inline Poly cell(const Row& v,int i){
    if(i<0)return Poly(v[0],v[0],v[0]);
    return Poly(v[i?i-1:0],v[i],v[i+1]);
}
struct Layer {
    int R,J,lo,hi;
    I weight,time=0,error=0;
    const Fee& fee;
    Row prev;
    Layer(int m,int j,int a,int b,const Fee& f):R(m),J(j),lo(a),hi(b),fee(f){
        check(m>=50&&m<=250&&J>=m&&J<=2*m,"spatial extent");
        check(5<=a&&a<=b&&b<=4095&&a==fee.k&&b*2<=a*3,"capacities");
        weight=B+up(W(B)*(b-a)*(b-a),16LL*a*a);
    }
    void valid(const Row& v)const{
        check(int(v.size())==2*J+2&&v.front()>=0&&v.back()<5000*U,"row size");
        I prevdiff=0;
        for(int i=1;i<int(v.size());i++){
            check(v[i]>=0&&v[i]<=5000*U,"row range");
            I diff=v[i]-v[i-1];
            check(prevdiff<=diff&&diff<=U,"convexity");
            prevdiff=diff;
        }
        check(prevdiff==U&&v[2*J]>=J*U,"tails");
    }
    void start(const Row& v){valid(v);prev=v;}
    I residual(const Row& v,int k,I dt)const{
        // Spatial unit 1/R; stored heights in units 1/(R U).
        I a=shift(k,R,time),n=a/A,b=a%A;
        const I div=I(2)*R*A*A;
        I result=0;
        for(int i=0;i<=2*J;i++){
          Poly o=cell(prev,i),u=cell(v,i);
          for(int s=0;s<=1;s++){
            I l=s?b:0,h=s?A:b,d=s?-b:A-b;
            if(h==l)continue;
            int j=i-int(n)-1+s;
            Poly vo=cell(prev,j),vu=cell(v,j);
            for(int e=0;e<3;e++){
              I L=e==2?h:l,H=e==0?l:h;
              W old=o.coefficient(L,H),neu=u.coefficient(L,H);
              W delta=std::max<W>(0,std::max(
                  vo.coefficient(L+d,H+d)-o.coefficient(L,H,-a),
                  vu.coefficient(L+d,H+d)-u.coefficient(L,H,-a)));
              I x=up(delta*k,div);
              x=up(W(x)*weight,B);
              I cost=up(W(dt)*fee.upper(x),T);
              I inc=down(neu-old,div);
              result=std::max(result,cost-inc);
            }
          }
        }
        return result;
    }
    void next(const Row& v,I t){
        valid(v);
        check(time<t&&t<=T,"time");
        I e=residual(v,lo,t-time);
        if(hi!=lo)e=std::max(e,residual(v,hi,t-time));
        check(e<=U&&error+e<=U,"large error");
        error+=e;prev=v;time=t;
    }
    I root()const{
        check(time==T,"incomplete");
        return up(W(prev[J-1])+6*prev[J]+prev[J+1],8LL*R);
    }
    I bound()const{return error+root()+fee.cost;}
};
} // namespace proof
