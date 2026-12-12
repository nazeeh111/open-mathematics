// One sign fixed by the two reflections separately, the other even in j.
// Both column margins are forced to 1 at 0 and opposite 3*chi elsewhere.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <numeric>
#include <cstdlib>
using namespace std;
using L=long long;
using T=array<int,3>;
using Y=array<int,9>;
using H=array<int,4>;
using K=array<int,5>;
static void require(bool x){if(!x){cerr<<"Klein test failed\n";abort();}}
static int res(int i){return (i-1)%4==0?1:-1;}
static int norm(T u){return u[0]*u[0]+u[1]*u[1]+u[2]*u[2];}
static vector<T> triples(int s){
 vector<T> v;
 for(int a=-21;a<=21;a+=2)for(int b=-21;b<=21;b+=2){
    T x{a,b,s-a-b};
    if(abs(x[2])<=21&&norm(x)<=579)v.push_back(x);
 }
 sort(v.begin(),v.end(),[](auto x,auto y){return norm(x)<norm(y);});
 return v;
}
static K key(Y a){
 K k{};
 for(int j=0;j<5;j++)for(int r=0;r<9;r++)k[j]+=a[r]*a[(r+j)%9];
 return k;
}
static H center={1,-1,1,-1};
static map<H,int> needed;
static void nine(int x,T s){
 int y=(x-1)/2,z=(1-x)/2;
 map<K,vector<H>> first;
 int raw=0,match=0;
 for(auto q:triples(z)){
    int a=q[0],b=q[1],c=q[2];
    if(res(a)!=1||res(b)!=-1||res(c)!=-1)continue;
    Y v{1,a,c,y,b,b,y,c,a};
    auto k=key(v);
    if(k[0]>585)continue;
    H diff{};
    for(int h=0;h<4;h++){
       require((center[h]-v[h+1])%4==0);
       diff[h]=(center[h]-v[h+1])/4;
    }
    require(accumulate(diff.begin(),diff.end(),0)==0);
    first[k].push_back(diff);raw++;
 }
 auto p=triples(s[0]),q=triples(s[1]),r=triples(s[2]);
 for(T a:p)for(T b:q)for(T c:r){
    if(norm(a)+norm(b)+norm(c)>585)break;
    Y u{a[0],b[0],c[0],a[1],b[1],c[1],a[2],b[2],c[2]};
    int w=0;
    for(int v:u)w+=res(v);
    if(w!=1)continue;
    K k=key(u);
    for(int j=0;j<5;j++)k[j]=(j?-74:594)-k[j];
    auto it=first.find(k);if(it==first.end())continue;
    for(auto h:it->second){needed[h]++;match++;}
 }
 cout<<"nine "<<x<<" "<<raw<<" "<<match<<endl;
}
constexpr int N=72;
static int cs[333];
using Spec=array<int,N>;
struct Row {int code;Spec value;};
static Spec base,weight[18][4];
static map<H,vector<Row>> pos,neg;
static int power(int u,int n,int p){int v=1;while(n-->0)v=u*v%p;return v;}
static void build(){
 for(int h=1;h<=4;h++)for(int j=0;j<18;j++){
    int k=power(2,j,37),f=(h-1)*18+j;
    for(int r=-4;r<=4;r++){
       int t=abs(r),idx=(37*r*h+333*2)%333;
       base[f]+=cs[idx]*(t?center[t-1]:1);
       for(int i=0;i<18;i++){
          int u=power(2,i,37);
          int y=9*(k*u%37);
          int c=cs[(idx+y)%333]+cs[(idx-y+333)%333];
          for(int l=0;l<4;l++)
             weight[i][l][f]+=c*(i%2?-1:1)*(t==0||t==l+1?-1:1);
       }
    }
 }
 for(int half=0;half<2;half++){
    for(int n=0;n<(1<<18);n++){
       if(!half){
           int v=n;
           for(int j=1;j<9&&v>=n;j++)v=(v>>2)|((v&3)<<16);
           if(v<n)continue;
       }
       H hist{};
       Row e{n,{}};
       for(int j=0;j<9;j++){
           int a=(n>>(2*j))&3;
           ++hist[a];
           for(int k=0;k<N;k++)e.value[k]+=weight[2*j+half][a][k];
       }
       (half?neg:pos)[hist].push_back(e);
    }
 }
}
static L total,pass;
static void scan(H d){
 L raw=0,hits=0;
 for(auto& x:pos){
    H r;for(int i=0;i<4;i++)r[i]=x.first[i]-d[i];
    auto it=neg.find(r);if(it==neg.end())continue;
    auto& a=x.second;
    auto& b=it->second;
    raw+=L(a.size())*b.size();
    for(auto& u:a){
        Spec t;
        int order[N];
        for(int j=0;j<N;j++){t[j]=base[j]+u.value[j];order[j]=j;}
        for(int k=0;k<5;k++){
           int hi=k;
           for(int j=k+1;j<N;j++)if(abs(t[order[j]])>abs(t[order[hi]]))hi=j;
           swap(order[k],order[hi]);
        }
        for(auto& v:b){
           int k=0;
           for(;k<N;k++)if(abs(t[order[k]]+v.value[order[k]])>25846028)break;
           if(k==N){
              ++hits;
              cout<<"row "<<u.code<<" "<<v.code<<endl;
           }
        }
    }
 }
 cout<<"tested";
 for(int x:d)cout<<" "<<x;
 cout<<" "<<needed.at(d)<<" "<<raw<<" "<<hits<<endl;total+=raw;pass+=hits;
}
int main(int argc,char**){
 int c;require(bool(cin>>c)&&c==25846028);
 for(auto& v:cs)require(bool(cin>>v));
 nine(3,{-11,-5,17});nine(-5,{-15,3,13});nine(11,{-13,5,9});nine(-13,{-7,-3,11});
 cout<<"cases "<<needed.size()<<endl;
 if(argc>1||needed.empty())return 0;
 build();
 for(auto& a:needed)scan(a.first);
 cout<<"all "<<total<<" "<<pass<<endl;
}
