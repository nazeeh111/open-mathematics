// Solve the first two autocorrelation moment equations for a single word.
// q=1 is diagonal in ninth-root coordinates. If a spectral pair of
// coefficients vanishes, q=2 forces one of the two new values to vanish.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using W=array<int,9>;
using Y=array<int,4>;
int md(int x){int v=x%37;return v<0?v+37:v;}
int inv[37],root[9];
int ev(W x,int t){
 int v=0;for(int i=0;i<9;++i)v+=x[i]*root[t*i%9];return md(v);
}
Y value(W x,W c,int degree){
 Y y{};
 for(int r=1;r<=4;++r){
    int n=0;
    for(int i=0;i<9;++i){
       int d=c[(i+r)%9]-c[i];
       n+=x[(i+r)%9]*x[i]*d*(degree==1?1:d);
    }
    y[r-1]=md(n);
 }
 return y;
}
static vector<int> roots[37][37][37];
uint64_t tested[5]{};
struct Solve{
 W x,f[4];
 int q[4][4][4]{};
 set<W> seen;
 void eval(){
    for(int j=0;j<4;++j){
       assert(value(x,f[j],1)==Y{});
       Y v=value(x,f[j],2);
       for(int h=0;h<4;++h)q[h][j][j]=v[h];
    }
    for(int j=0;j<4;++j)for(int k=j+1;k<4;++k){
       W a;for(int i=0;i<9;++i)a[i]=md(f[j][i]+f[k][i]);
       Y v=value(x,a,2);
       for(int h=0;h<4;++h)q[h][j][k]=md(v[h]-q[h][j][j]-q[h][k][k]);
    }
    auto apply=[&](Y u){
       for(int h=1;h<4;++h){
          int s=0;
          for(int i=0;i<4;++i)for(int j=i;j<4;++j)s+=u[i]*u[j]*q[h][i][j];
          if(s%37)return;
       }
       W w{};
       for(int j=0;j<9;++j)for(int i=0;i<4;++i)w[j]=md(w[j]+f[i][j]*u[i]);
       int a=0;for(int v:w)if(v){a=inv[v];break;}
       assert(a&&w[0]==0);
       for(int& v:w)v=md(v*a);
       assert(value(x,w,1)==Y{}&&value(x,w,2)==Y{});
       seen.insert(w);
    };
    auto p=q[0];
    for(int i=0;i<2;++i)
    for(int j=0;j<(i?37:2);++j)
    for(int k=0;k<(i||j?37:2);++k){
       int A=p[3][3],B=md(p[0][3]*i+p[1][3]*j+p[2][3]*k);
       int C=md(p[0][0]*i+p[1][1]*j*j+p[2][2]*k*k+p[0][1]*i*j+p[0][2]*i*k+p[1][2]*j*k);
       if(!i&&!j&&!k){if(!A)apply({0,0,0,1});continue;}
       for(int l:roots[A][B][C])apply({i,j,k,l});
    }
 }
 void fill(int t,int count){
    if(t==5){++tested[count];eval();return;}
    int a=ev(x,t),b=ev(x,9-t);
    auto one=[&](int u,int v,int n){
       for(int i=0;i<9;++i)f[t-1][i]=md((u*(root[(9-t)*i%9]-1)+v*(root[t*i%9]-1))*inv[md(x[i])]);
       fill(t+1,n);
    };
    if(a||b)one(a,b,count);
    else{one(1,0,count+1);one(0,1,count+1);}
 }
};
int main(){
 root[0]=1;for(int j=1;j<9;++j)root[j]=root[j-1]*16%37;
 assert(root[8]*16%37==1&&root[3]!=1);
 for(int i=0;i<37;++i)for(int j=0;j<37;++j){
    if(i*j%37==1)inv[i]=j;
    for(int k=0;k<37;++k)roots[i][j][md(-k*(i*k+j))].push_back(k);
 }
 string cmd;
 int n=0,active=0,both=0;uint64_t hits=0,shared=0;
 map<int,int> hist;
 while(cin>>cmd){
    int h;cin>>h;Solve p{};
    assert(cmd=="word");int s=0;
    for(int& v:p.x){cin>>v;assert(v%3&&abs(v)<=21);s+=v;}
    assert(cin&&s==1);
    p.fill(1,0);++n;both+=h;active+=!p.seen.empty();
    hits+=p.seen.size();shared+=p.seen.size()*h;++hist[p.seen.size()];
    for(auto w:p.seen){
       cout<<"case "<<h;
       for(auto y:{p.x,w})for(int j:y)cout<<' '<<j;
       cout<<"\n";
    }
 }
 cout<<"counts "<<n<<' '<<both<<' '<<active<<' '<<hits<<' '<<shared;
 for(auto r:tested)cout<<' '<<r;
 cout<<"\n";
 for(auto [n,c]:hist)cout<<"bin "<<n<<' '<<c<<"\n";
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
