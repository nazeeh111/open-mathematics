// c++ -O3 -std=c++17 min-pivot-search.cpp -o min-pivot-search.local
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Graph=array<unsigned,18>;
int first(unsigned s){return __builtin_ctz(s);}
unsigned bit(int i){return 1u<<i;}
int size(unsigned s){return __builtin_popcount(s);}
struct Score { double margin; int negative; };
struct Search {
 int m,d;
 unsigned X,all;
 mt19937 rng;
 vector<int64_t> dp;
 Search(int n,int deg,int seed):m(n-1),d(deg),X(bit(deg)-1),all(bit(m)-1),rng(seed),dp(bit(m)*m){}
 array<int64_t,18> ends(const Graph& g,unsigned starts) {
    fill(dp.begin(),dp.end(),0);
    array<int64_t,18> totals{};
    for(unsigned b=starts;b;b&=b-1){int v=first(b);dp[bit(v)*m+v]=1;}
    for(unsigned s=1;s<=all;++s) for(unsigned vs=s;vs;vs&=vs-1) {
      int v=first(vs); auto val=dp[s*m+v];if(!val)continue;
      if(s&(s-1)) totals[v]+=val;
      for(unsigned bs=g[v]&~s;bs;bs&=bs-1) {int w=first(bs);dp[(s|bit(w))*m+w]+=val;}
    }
    return totals;
 }
 Score eval(const Graph& g) {
    Graph rev{};
    for(int i=0;i<m;++i) rev[i]=all^(bit(i)|g[i]);
    auto in=ends(g,X),out=ends(rev,all^X);
    Score s{1.,0};
    for(int i=0;i<m;++i){
      int64_t num=(X&bit(i)) ? in[i]-out[i] : out[i]-in[i];
      double den=max<int64_t>(1,in[i]+out[i]);
      s.margin=min(s.margin,num/den);s.negative+=(num<0);
    }
    return s;
 }
 bool valid(const Graph& g)const {
    for(int v=0;v<m;++v) if(size(g[v])+!(X&bit(v))<d) return false;
    return true;
 }
 Graph seed(){
    const int q=m%2?m:m+1;
    unsigned steps=0;
    for(int v=1;v<=q/2;++v)steps |= bit((rng()&1)?v:q-v);
    Graph h{};
    for(int i=0;i<m;++i)for(int j=0;j<m;++j)if(steps&bit((j-i+q)%q))h[i]|=bit(j);
    vector<int> perm(m);iota(perm.begin(),perm.end(),0);
    shuffle(perm.begin(),perm.end(),rng);
    stable_sort(perm.begin(),perm.end(),[&](int v,int w){return size(h[v])>size(h[w]);});
    Graph g{};
    for(int i=0;i<m;++i)for(int j=0;j<m;++j)if(h[perm[i]]&bit(perm[j]))g[i]|=bit(j);
    if(!valid(g))abort();
    return g;
 }
 Graph propose(const Graph& g){
    Graph h=g;
    int i=rng()%m,j=rng()%(m-1);if(j>=i)++j;
    if(!(h[i]&bit(j)))swap(i,j);
    unsigned third=h[j]&~h[i]&~bit(i);
    if(third && rng()%3==0){
      int n=rng()%size(third);while(n--)third&=third-1;
      int k=first(third);
      h[j]^=bit(k);h[k]^=bit(j);h[k]^=bit(i);h[i]^=bit(k);
    }
    h[i]^=bit(j);h[j]^=bit(i);return h;
 }
 void run(int trials,int steps){
    Score best{-2.,m};Graph champion{};int evaluated=0;
    for(int trial=0;trial<trials;++trial) {
      Graph g=trial%4==3?champion:seed();Score s=eval(g);
      auto energy=[&](Score a){return a.margin-(trial%2?.1*a.negative:0);};
      auto record=[&](){if(s.margin>best.margin){best=s;champion=g;}};
      record();
      for(int t=0;t<steps && best.margin<0;++t) {
        auto h=propose(g);if(!valid(h))continue;
        Score a=eval(h);++evaluated;
        if(a.margin>best.margin){best=a;champion=h;}
        double temp=.08*exp(-3.8*t/steps),u=(rng()+1.)/4294967297.;
        if(energy(a)-energy(s)>temp*log(u)){g=h;s=a;}
      }
      if(best.margin>=0)break;
    }
    cout<<m+1<<" "<<d<<" "<<evaluated<<" "<<setprecision(9)<<best.margin<<" "<<best.negative<<" rows";
    for(int i=0;i<m;++i)cout<<' '<<(champion[i]|((X&bit(i))?0:bit(m)));
    cout<<' '<<X<<endl;
 }
};
int main(int argc,char** argv){
 if(argc!=6)return 2;
 int n=atoi(argv[1]),d=atoi(argv[2]),r=atoi(argv[3]),t=atoi(argv[4]),s=atoi(argv[5]);
 if(n<5||n>17||d<1||2*d>n-1||r<1||t<1)return 2;
 Search(n,d,s).run(r,t);
}
