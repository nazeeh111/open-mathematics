// Check the center table without using projective moment keys.
// Normalize the last nonzero coordinate on the first side. On the
// second side try all 36 scalings. Hash the eight actual residues.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,9>;
constexpr V P[2][2]={
 {{7,7,-11,7,-1,-1,1,-7,-1},{7,7,1,-1,-13,1,-1,1,-1}},
 {{7,7,-11,-1,-7,7,-1,1,-1},{7,1,1,7,-1,-1,1,-13,-1}}
};
int md(int x){int v=x%37;return v<0?v+37:v;}
constexpr int RAD=1<<23;
static uint64_t hashvalue(U k){return (k*0x9e3779b97f4a7c15ULL)>>(64-23);}
struct Item{U k;int order;int next;};
vector<Item> db;
vector<int> head(RAD,-1);
vector<unsigned char> testbits(RAD);
int current,idx;
long long tried;
int matched;
V x;
U val[37][37];
int inverse[37];
struct Moments{array<int,4> l{},q{};};
Moments compute(const V& weight,const V& u){
 Moments r{};
 for(int j=0;j<9;j++){
    int a=weight[j]*u[j],b=a*u[j];
    for(int i=1;i<=4;i++){
       int f=(j+9-i)%9,g=(j+i)%9;
       r.l[i-1]+=a*(weight[f]-weight[g]);
       r.q[i-1]+=b*(weight[f]+weight[g])-2*a*u[g]*weight[g];
    }
 }
 for(int j=0;j<4;j++){r.l[j]=md(r.l[j]);r.q[j]=md(r.q[j]);}
 return r;
}
U key(const Moments& m,int a,int b){
 U u=0;
 for(int j=0;j<4;++j)u=37*u+val[m.l[j]][a];
 for(int j=0;j<4;++j)u=37*u+val[m.q[j]][b];
 return u;
}
U bitmap(U k){return ((k^(k>>17))*0xd1342543de82ef95ULL)>>(64-26);}
void visit(int mask,int y,int z){
 auto m=compute(P[current][idx],x);
 if(!idx){
    U k=key(m,1,1);
    int& r=head[hashvalue(k)];
    U t=bitmap(k);testbits[t>>3]|=1<<(t&7);
    db.push_back({k,mask+(y<<16)+(z<<22),r});r=int(db.size())-1;
    return;
 }
 for(int v=1;v<=(mask?36:1);++v){
    ++tried;U k=key(m,37-v,md(-v*v));
    U t=bitmap(k);if(!(testbits[t>>3]>>(t&7)&1))continue;
    for(int l=head[hashvalue(k)];l!=-1;l=db[l].next)if(db[l].k==k){
       int u=db[l].order;
       if(!(u&65535)&&v!=1)continue;
       int slots[4]={0,1,u>>16&63,u>>22};
       V a{},b{};int scale=0;
       for(int j=1;j<9;++j){
          a[j]=slots[u>>(2*(j-1))&3];b[j]=md(v*x[j]);
       }
       for(auto w:{a,b})for(int h:w)if(h&&!scale)scale=inverse[h];
       if(!scale)scale=1;
       cout<<"pair "<<current;
       for(auto w:{a,b})for(int h:w)cout<<' '<<md(scale*h);
       cout<<"\n";++matched;
    }
 }
}
void run(int step,int parts){
 for(int code=0;code<65536;++code){
    if(idx&&code%parts!=step)continue;
    int l=0;
    for(int j=8;j>=1;--j){
       int h=code>>(2*(j-1))&3;
       if(h>l+1){l=-1;break;}
       l=max(h,l);
    }
    if(l<0)continue;
    for(int y=l>=2?2:0;y<(l>=2?37:1);++y)for(int z=l>=3?2:0;z<(l>=3?37:1);++z){
       if(l>=3&&z==y)continue;
       int values[4]={0,1,y,z};
       for(int j=1;j<9;++j)x[j]=values[code>>(2*(j-1))&3];
       visit(code,y,z);
    }
 }
}
int main(int argc,char**argv){
 assert(argc==4);current=atoi(argv[1]);int step=atoi(argv[2]),parts=atoi(argv[3]);
 for(int a=0;a<37;++a)for(int b=0;b<37;++b){
    val[a][b]=md(a*b);if(val[a][b]==1)inverse[a]=b;
 }
 db.reserve(9352431);
 run(0,1);
 assert(db.size()==9352431);
 idx=1;run(step,parts);
 cout<<"counts "<<current<<' '<<tried<<' '<<matched<<"\n";
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
