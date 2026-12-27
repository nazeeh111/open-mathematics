// Test order-three invariance of a single autocorrelation by row moments.
// The row sums and centers have already passed the first two moments.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,9>;
using Seq=array<int,12>;
struct Node{
 int next[37];
 int size=0,id=-1;
 vector<int> active;
 Node(){fill(next,next+37,-1);}
};
vector<Node> trie;
int root[75],fac[37],f[37],idx[37],signs[8192][37];
int mod(int v){int q=v%37;return q<0?q+37:q;}
int inv(int v){for(int i=1;i<37;++i)if(mod(i*v)==1)return i;abort();}
void prep(){
 f[0]=fac[0]=1;
 for(int i=1;i<37;++i){fac[i]=mod(fac[i-1]*i);f[i]=inv(fac[i]);}
 idx[0]=12;for(int i=0,v=1;i<36;++i,v=2*v%37)idx[v]=i%12;
 fill(root,root+75,-1);
 for(int code=0;code<8192;++code){
    int s=0;Seq v{};
    for(int i=0;i<37;++i){
       int r=signs[code][i]=2*(code>>idx[i]&1)-1;s+=r;
       int y=i*i*i%37,t=1;
       for(int j=0;j<12;++j){v[j]+=r*t;t=t*y%37;}
    }
    if(abs(s)>21)continue;
    if(root[37+s]<0){root[37+s]=trie.size();trie.emplace_back();}
    int i=root[37+s];
    for(int e=1;e<12;++e){
       int a=mod(v[e]*f[3*e]);
       if(trie[i].next[a]<0){
          trie[i].active.push_back(a);trie[i].next[a]=trie.size();trie.emplace_back();
       }
       ++trie[i].size;trie[i].id=code;i=trie[i].next[a];
    }
    assert(!trie[i].size);
    trie[i].size=1;trie[i].id=code;
 }
}
struct Trial{
 W x,c,m[12];
 int id;
 int base[4][9][36]{};
 U nodes[12]{},probes[12]{},exact=0,passed=0;
 static constexpr U mask=(U(1)<<37)-1;
 void check(W ptr){
    W label;U b[9];
    for(int i=0;i<9;++i){
       auto& a=trie[ptr[i]];
       assert(a.size==1);label[i]=a.id;
       b[i]=0;
       for(int j=0;j<37;++j)if(signs[a.id][j]==1)b[i]|=U(1)<<((j+c[i])%37);
    }
    ++exact;
    auto score=[&](int s,int d){
       int y=0;
       for(int i=0;i<9;++i){
          U u=b[(i+s)%9];
          y+=__builtin_popcountll(b[i]^(((u>>d)|(u<<(37-d)))&mask));
       }
       return y;
    };
    for(int s=1;s<=4;++s)for(int d=1;d<37;++d)if(score(s,d)!=score(s,10*d%37))return;
    ++passed;
    if(passed<=100000){
       cout<<"word "<<id;
       for(int i:label)cout<<' '<<i;
       cout<<"\n";
    }
 }
 struct System{
    int a[8][10]{};
    W col{},non{};
    int rank=0,n=0;
    bool reduce(W ptr){
       W perm; iota(perm.begin(),perm.end(),0);
       stable_sort(perm.begin(),perm.end(),[&](int i,int j){
           return trie[ptr[i]].active.size()>trie[ptr[j]].active.size();});
       for(int i:perm){
          int k=rank;
          while(k<8&&!a[k][i])++k;
          if(k==8){non[n++]=i;continue;}
          swap(a[rank],a[k]);
          int t=inv(a[rank][i]);
          for(auto& v:a[rank])v=v*t%37;
          for(int j=0;j<8;++j)if(j!=rank){
             int w=a[j][i];
             for(int r=0;r<10;++r)a[j][r]=mod(a[j][r]-w*a[rank][r]);
          }
          col[rank++]=i;
       }
       for(int j=rank;j<8;++j)if(a[j][9])return false;
       return true;
    }
 };
 void advance(int e,W ptr,System& M,int t){
    if(t<M.n){
       int j=M.non[t];int p=ptr[j];
       for(int v:trie[p].active){
          ptr[j]=trie[p].next[v];m[e][j]=v;advance(e,ptr,M,t+1);
       }
       return;
    }
    ++probes[e];
    for(int r=0;r<M.rank;++r){
       int j=M.col[r],v=M.a[r][9];
       for(int k=0;k<M.n;++k)v-=m[e][M.non[k]]*M.a[r][M.non[k]];
       int z=mod(v);ptr[j]=trie[ptr[j]].next[z];
       if(ptr[j]<0)return;
       m[e][j]=z;
    }
    solve(e+1,ptr);
 }
 void solve(int e,W ptr){
    ++nodes[e-1];
    bool single=true;
    for(int p:ptr)single&=trie[p].size==1;
    if(single){check(ptr);return;}
    assert(e<=11);
    System M{};
    for(int h=0;h<4;++h)for(int z=1;z<=2;++z){
       auto& r=M.a[h*2+z-1];
       int q=3*e+z;
       for(int i=0;i<9;++i){
          int j=(i+h+1)%9;
          auto& p=base[h][i];
          for(int a=0;a<=e;++a)for(int b=0;a+b<=e;++b){
             int u=(a%2?-1:1)*p[q-3*(a+b)];
             if(a==e)r[i]+=u*m[0][j];
             else if(b==e)r[j]+=u*m[0][i];
             else r[9]-=u*m[a][i]*m[b][j];
          }
       }
       for(int& v:r)v=mod(v);
    }
    if(M.reduce(ptr))advance(e,ptr,M,0);
 }
 void run(){
    W ptr;
    for(int i=0;i<9;++i){
       ptr[i]=root[x[i]+37];assert(ptr[i]>=0);m[0][i]=mod(x[i]);
       for(int h=0;h<4;++h){
          int d=mod(c[(i+h+1)%9]-c[i]),r=1;
          for(int j=0;j<=35;++j){
             base[h][i][j]=r*f[j]%37;
             r=r*d%37;
          }
       }
    }
    solve(1,ptr);
    cout<<"tally "<<id<<' '<<exact<<' '<<passed;
    for(auto n:nodes)cout<<' '<<n;
    for(auto n:probes)cout<<' '<<n;
    cout<<endl;
    assert(passed<=100000);
 }
};
int main(){
 prep();string tag;int i=0,h;
 while(cin>>tag&&tag=="case"){
    Trial t{};
    t.id=i++;cin>>h;
    for(int& v:t.x)cin>>v;
    for(int& v:t.c)cin>>v;
    assert(cin);t.run();
 }
 cerr<<"count "<<i<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
