// Cross-check by a walk around the center of each projected interval.
// Uses another precision, reversed parity transform and real-norm convention.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using I=int64_t;
using Mask=uint64_t;
using R=array<I,36>;
static constexpr I Q=1<<22;
static void check(bool c){if(!c)abort();}
struct Audit {
 R row[36],n,v,mu[36]{},h;
 Mask next[36];
 I num=0,leaves=0,small=0,minimum=99999;
 void load(){
  for(int i=0;i<36;i++){
    for(I& t:row[i])check(bool(cin>>t)&&abs(t)<=20);
    check(bool(cin>>h[i]>>next[i])&&h[i]>0&&h[i]<10000000000LL);
    for(int j=0;j<i;j++)check(bool(cin>>mu[i][j])&&abs(mu[i][j])<100*Q);
  }
 }
 I eval(){
   leaves++;v.fill(0);
   for(int j=0;j<36;j++)if(n[j])for(int i=0;i<36;i++)v[i]+=row[j][i]*n[j];
   I a=0;
   for(int j=0;j<18;j++){
        I l=v[j],r=v[j+18];a+=l*l+r*r+(l-r)*(l-r);
   }
   check(!(a%2));return a/2;
 }
 template<int step,class Fn> void search(I budget,int j,I tol,R& shift,Mask bits,bool active,Fn& hit){
   if(j<0){hit();return;}
   num++;
   int f=step==1?0:(bits>>j)&1;
   I m=shift[j]+f*Q;
   I x=m<=0?(-m)/(step*Q):-((m+Q*step-1)/(step*Q));
   I p=step*x+f;
   check(shift[j]+Q*p<=0&&shift[j]+Q*(p+step)>0);
   for(int dir=-1;dir<=1;dir+=2){
      for(I k=p+(dir>0?step:0);;k+=dir*step){
         if(step==1&&!active&&k<0)break;
         check(abs(k)<1000000);
         I v=max(I(0),abs(shift[j]+k*Q)-tol);
         if(v>(I(1)<<39))break; // Even at h=1 this exceeds the initial budget.
         __int128 cost=(__int128(v)*v*h[j])>>44;
         if(cost>budget)break;
         n[j]=k;
         if(k!=0)for(int z=0;z<j;z++)shift[z]+=k*mu[j][z];
         search<step>(budget-I(cost),j-1,tol+abs(k),shift,bits,active||k!=0,hit);
         if(k!=0)for(int z=0;z<j;z++)shift[z]-=k*mu[j][z];
      }
   }
 }
};
static Audit A[2];
static int label;
static void test(int flip,I cap){
   auto& a=A[flip];auto& b=A[1-flip];
   a.num=a.leaves=b.num=b.leaves=0;
   I match=0;
   auto near=[&](){
       I d=a.eval();
       if(d==0||d>cap)return;
       ++a.small;
       a.minimum=min(a.minimum,d);
       if(label>3)return;
       Mask need=0;for(int j=0;j<36;j++)if(a.n[j]%2)need^=a.next[j];
       auto far=[&](){
          I e=b.eval();for(int j=0;j<36;j++)check(!((b.v[j]+a.v[j])%2));
          if(d+e<=234){++match;cout<<"hit "<<d<<" "<<e<<endl;}
       };
       R shift{};
       b.search<2>((234-d)*Q,35,0,shift,need,true,far);
   };
   R shift{};
   a.search<1>(cap*Q,35,0,shift,0,false,near);
   cout<<label<<" "<<flip<<" "<<a.minimum<<" "<<2*a.small<<" "<<match<<" "<<a.num<<" "<<b.num<<endl;
   check(match==0);
}
int main(){
 check(bool(cin>>label));
 for(auto& a:A)a.load();
 test(0,label<4?117:343);test(1,label<4?117:label==6?352:343);
}
