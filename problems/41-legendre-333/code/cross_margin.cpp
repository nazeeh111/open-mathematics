// Powers of projections of a row invariant under reflection of r.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using W=array<int,37>;
using Mask=uint64_t;
static void need(bool x){if(!x)exit(2);}
static int mod(int x){return (x%3+3)%3;}
static int red(int x){x=(x%37+37)%37;return min(x,37-x);}
static int correlation(const W& d,int v){
    int s=0;
    for(int j=0;j<37;j++)s+=d[j]*d[(j+v)%37];
    return s;
}
using U=uint32_t;
static U flip(U a){return (a>>16)|(a<<16);}
static U sum3(U a,U b){U x=a^b;return (x&~flip(x))|flip(a&b);}
static U bit(int k,int x){return x?(1u<<(k+(x-1)*16)):0;}
static int val[4096];
static int key(U x){return val[x&4095]+2*val[x>>16];}
static int first[531441],nxt[1<<18],num[1<<18];
static int mt[4]={2,-4,8,-10};
struct Test{
 int id,u;
 int n=0,slot[37],L=0,pairs[12][2];
 W base,margin;
 U rhs=0,v[37]{};
 int target[4];
 int split;
 Mask stats[5]{};
 void start(){
    need(u==6||u==10);
    for(int j=0;j<37;j++){
       vector<int> opts;
       for(int p=-3;p<=3;p+=2)for(int q=-3;q<=3;q+=2)if(p+2*q==margin[j])opts.push_back((p-q)/2);
       sort(opts.begin(),opts.end());need(opts.size()==1||opts.size()==2);
       base[j]=opts[0];
       if(opts.size()>1){need(opts[1]-opts[0]==3);slot[n++]=j;}
    }
    for(int k=0;k<4;k++){
       int r=mt[k]-accumulate(base.begin(),base.end(),0);need(r%3==0);target[k]=r/3;
    }
    for(int i=1;i<=18;i++){
       int best=i;
       for(int p=red(i*u);p!=i;p=red(p*u))best=min(best,p);
       if(best==i)continue;
       need(L<12);
       pairs[L][0]=i;pairs[L][1]=best;
       int w=correlation(base,best)-correlation(base,i);need(w%3==0);
       rhs|=bit(L,mod(w/3));
       for(int j=0;j<n;j++){
          int k=slot[j]+37;
          v[j]|=bit(L,mod(base[(k+i)%37]+base[(k-i)%37]-base[(k+best)%37]-base[(k-best)%37]));
       }
       ++L;
    }
    need(L==(u==10?12:9));
    split=n/2;need(split<=18);
 }
 void actual(Mask bits,int t){
    stats[1]++;
    W d=base;
    for(Mask a=bits;a;a&=a-1)d[slot[__builtin_ctzll(a)]]+=3;
    need(accumulate(d.begin(),d.end(),0)==mt[t]);
    if(inner_product(d.begin(),d.end(),d.begin(),0)>167)return;
    stats[2]++;
    bool fixed=true;
    for(int i=1;i<37;i++)if(d[i]!=d[i*u%37]){fixed=false;break;}
    if(fixed){stats[3]++;return;}
    for(int j=0;j<L;j++)if(correlation(d,pairs[j][0])!=correlation(d,pairs[j][1]))return;
    stats[4]++;
    cout<<"test "<<id<<" "<<t<<" ";
    for(int m:d)cout<<m+3;
    cout<<"\n";
 }
 void build(int j,U x,int k,int b){
    if(j<split){build(j+1,x,k,b);build(j+1,sum3(x,v[j]),k+1,b|(1<<j));return;}
    int r=key(x);
    nxt[b]=first[r];first[r]=b;num[b]=k;
 }
 void walk(int j,U x,int k,Mask b){
    if(j<n){
        walk(j+1,x,k,b);walk(j+1,sum3(x,flip(v[j])),k+1,b|(Mask(1)<<j));return;
    }
    for(int q=first[key(x)];q!=-1;q=nxt[q]){
       stats[0]++;
       int w=k+num[q];
       for(int t=0;t<4;t++)if(w==target[t])actual(b|q,t);
    }
 }
 void run(){
    start();fill(first,first+531441,-1);
    build(0,0,0,0);walk(split,rhs,0,0);
    cout<<"done "<<id<<" "<<u<<" "<<n;
    for(auto x:stats)cout<<" "<<x;
    cout<<endl;
 }
};
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  for(int i=1;i<4096;i++)val[i]=3*val[i/2]+(i&1);
  int id,u;
  while(cin>>id>>u){
     Test t;t.id=id;t.u=u;
     for(int& x:t.margin)need(bool(cin>>x));
     t.run();
  }
  need(cin.eof());
}
