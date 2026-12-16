// H3-fixed integral functions on the 37-coordinate. The first
// twelve entries index 2^i <10>, the last entry is at zero.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Vec=array<int,13>;
using U=uint64_t;
using Six=array<int,6>;
static int ix[37],gen[12];
static void need(bool ok){if(!ok){cerr<<"bad data\n";exit(2);}}
static int cs[12],sn[12];
struct Test {int x[6]{},y[6]{};};
static Test dots[4][343];
static int cosine[333];
static void prepare(){
  int n;need(bool(cin>>n)&&n==25846028);
  for(int& a:cosine)need(bool(cin>>a));
  ix[0]=12;
  for(int i=0,j=1;i<36;i++,j=j*2%37){
     ix[j]=i%12;gen[i%12]=j;
     int c=cosine[9*j];
     int low=0,high=1000001;
     while(high-low>1){
        int k=(low+high)/2;
        if(1LL*c*c+1LL*k*k<=1000000000000LL)low=k;else high=k;
     }
     int a=abs(c);
     need(low>13&&1LL*(low-13)*(low-13)+1LL*(a+1)*(a+1)<=1000000000000LL);
     need(1LL*(low+13)*(low+13)+1LL*(a-1)*(a-1)>=1000000000000LL);
     cs[i%12]+=c;
     sn[i%12]+=(j<19?low:-low);
  }
  for(int i=0;i<4;i++)for(int v=0;v<343;v++){
     int x=v;
     Test& t=dots[i][v];
     for(int j=0;j<3;j++){
       int u=x%7-3;x/=7;
       for(int k=0;k<6;k++){
          int q=(3*i+j+k)%12;
          t.x[k]+=cs[q]*u;t.y[k]+=sn[q]*u;
       }
     }
  }
}
static inline int ptr3(const Vec& a,int k){return a[k]+7*a[k+1]+49*a[k+2]+171;}
static inline bool bound(const Vec& a,int cut){
  auto& p=dots[0][ptr3(a,0)];auto& q=dots[1][ptr3(a,3)];
  auto& r=dots[2][ptr3(a,6)];auto& s=dots[3][ptr3(a,9)];
  for(int i=0;i<6;i++){
     int x=p.x[i]+q.x[i]+r.x[i]+s.x[i]+a[12]*1000000;
     int y=p.y[i]+q.y[i]+r.y[i]+s.y[i];
     if(1LL*x*x+1LL*y*y>1LL*cut*cut)return false;
  }
  return true;
}
static int mass(const Vec& a){int s=a[12];for(int i=0;i<12;i++)s+=3*a[i];return s;}
[[maybe_unused]] static int norm2(const Vec& a){int s=a[12]*a[12];for(int i=0;i<12;i++)s+=3*a[i]*a[i];return s;}
static int dot(const Vec& a,const Vec& b,int s){
  int z=0;
  for(int i=0;i<37;i++)z+=a[ix[i]]*b[ix[(i+s)%37]];
  return z;
}
static U pack(const Vec& a){
  U u=0;for(int i=0;i<13;i++)u|=U(a[i]+3)<<(3*i);return u;
}
[[maybe_unused]] static Vec unpack(U v){
  Vec a{};for(auto& x:a){x=(v&7)-3;v>>=3;}
  return a;
}
static U key(const Six& f){
  U best=~U(0);
  for(int d=0;d<6;d++){
    U x=0;
    for(int i=0;i<6;i++){int t=167+f[(d+i)%6];need(0<=t&&t<=334);x=x*512+t;}
    best=min(x,best);
  }
  return best;
}
// Retain the least rotation at 2^i <10> by a necklace recursion.
struct Source {
    Vec word{};
    U tried=0,accepted=0;
    int cut;
    template<class F>
    void next(int j,int p,int sum,int budget,F& take){
       if(budget<0||abs(sum)>3*(12-j)||sum*sum>(12-j)*budget)return;
       if(j==12){
          if(12%p==0){
             ++tried;
             if(bound(word,cut)){++accepted;take(word);}
          }
          return;
       }
       int first=j?word[j-p]:-3;
       int low=max(first,sum-3*(11-j)),high=min(3,sum+3*(11-j));
       for(int t=low;t<=high;t++){
          word[j]=t;
          next(j+1,t==first?p:j+1,sum-t,budget-t*t,take);
       }
    }
    template<class F>
    void run(int b,int s,int e,int threshold,F& take){
       cut=threshold;
       word[12]=b;
       need((s-b)%3==0);
       next(0,1,(s-b)/3,(e-b*b)/3,take);
    }
};
