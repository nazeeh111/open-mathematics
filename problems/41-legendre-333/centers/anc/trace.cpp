// Moving all eighteen centers independently. First compare invariant traces.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <ctime>
using namespace std;
using U=uint64_t;
using Vec=array<int,37>;
using Six=array<int,6>;
constexpr int N=457,Q=512;
constexpr U all=(U(1)<<37)-1;
U rot(U a,int k){return ((a>>k)|(a<<(37-k)))&all;}
int md(int t){return (t+111)%37;}
int prod(U a,U b){return 37-2*__builtin_popcountll(a^b);}
struct Trial{int a,b;Vec val;U h;};
Trial list[6][N];
U target,weights[37],colls,traces,frozen,restored,solved;
struct Term{U v;int a,b;};
vector<Term> pairs[2][Q];
void prepare(){
 int idx[37]={};idx[0]=12;
 for(int j=0,y=1;j<36;++j,y=(y*2)%37)idx[y]=j%12;
 U seed=783323891;
 for(int d=0;d<37;++d){
    seed+=0xd1342543de82ef95ULL;seed^=seed<<13;seed^=seed>>17;seed^=seed<<31;
    weights[d]=seed;target-=6*seed;
 }
 for(int k=0;k<2;++k){
    U row[9]={};
    for(auto& y:row){
       int code;cin>>code;assert(cin&&0<=code&&code<8192);
       for(int i=0;i<37;++i)if(code>>idx[i]&1)y|=U(1)<<i;
    }
    for(int t=0;t<3;++t){
       Vec p,q,r;
       for(int d=0;d<37;++d){
          p[d]=prod(row[t],rot(row[t+3],d));q[d]=prod(row[t+3],rot(row[t+6],d));
          r[d]=prod(row[t+6],rot(row[t],d));
       }
       int j=0;
       for(int u=0;u<37;++u)for(int v=0;v<37;++v){
          int s=u?u:v;
          if(s>md(10*s)||s>md(26*s))continue;
          Trial& x=list[3*k+t][j++];
          x.a=u;x.b=v;
          for(int d=0;d<37;++d)x.val[d]=p[md(d-u)]+q[md(d-v)]+r[md(d+u+v)];
          for(int d=0;d<37;++d)x.h+=weights[d]*(x.val[d]+x.val[md(10*d)]+x.val[md(26*d)]);
       }
       assert(j==N);
    }
 }
 for(int k=0;k<2;++k)for(int x=0;x<N;++x)for(int y=0;y<N;++y){
    U v=list[k*3][x].h+list[k*3+1][y].h;
    if(k)v=target-v;
    pairs[k][(v>>2)&(Q-1)].push_back({v,x,y});
 }
}
// Restore the three relative rotations for each nonzero pair of displacements.
void unpack(const Six& s,int j,Vec a,Six g,Six h){
 if(j==6){
    ++restored;
    for(int d=0;d<37;++d)if(a[d]!=-2)return;
    ++solved;
    cout<<"lift";
    for(int i=0;i<6;++i)cout<<' '<<g[i]<<' '<<h[i];
    cout<<"\n";return;
 }
 const Trial& x=list[j][s[j]];
 for(int u:{1,10,26}){
    g[j]=md(u*x.a);h[j]=md(u*x.b);
    int inv=u==10?26:u==26?10:1;
    Vec b=a;for(int d=0;d<37;++d)b[d]+=x.val[md(d*inv)];
    unpack(s,j+1,b,g,h);
    if(!s[j])break;
 }
}
void test(Six s){
 ++colls;
 for(int d=0;d<37;++d){
    int sum=0;
    for(int j=0;j<6;++j){
       auto& v=list[j][s[j]].val;
       sum+=v[d]+v[md(10*d)]+v[md(26*d)];
    }
    if(sum!=-6)return;
 }
 ++traces;
 if(s==Six{})++frozen;
 unpack(s,0,{},{},{});
}
struct Entry{U h;int next;uint16_t a,b,c;};
int main(){
 prepare();constexpr int m=1<<18;
 vector<int> head(m);vector<Entry> first;first.reserve(250000);
 vector<U> keep(1<<16);U a=0,b=0;
 for(int k=0;k<Q;k++){
    fill(head.begin(),head.end(),-1);fill(keep.begin(),keep.end(),0);
    first.clear();
    for(int z=0;z<N;++z){
       U d=list[2][z].h;
       assert((d&3)==(list[2][0].h&3));
       int t=(k-(d>>2)-int(((d&3)+((list[0][0].h+list[1][0].h)&3))>=4))&(Q-1);
       for(auto p:pairs[0][t]){
          U h=p.v+d;assert(((h>>2)&511)==U(k));
          int& u=head[h>>(64-18)];
          keep[(h>>18)&65535]|=U(1)<<(h>>12&63);
          first.push_back({h,u,uint16_t(p.a),uint16_t(p.b),uint16_t(z)});u=first.size()-1;
       }
    }
    a+=first.size();
    for(int z=0;z<N;++z){
       U d=0-list[5][z].h;
       int t=(k-(d>>2)-int(((d&3)+((target-list[3][0].h-list[4][0].h)&3))>=4))&(Q-1);
       for(auto p:pairs[1][t]){
          ++b;U h=p.v+d;assert(((h>>2)&511)==U(k));
          if(!(keep[(h>>18)&65535]>>(h>>12&63)&1))continue;
          for(int id=head[h>>(64-18)];id!=-1;id=first[id].next){
             const Entry& v=first[id];
             if(v.h==h)test({v.a,v.b,v.c,p.a,p.b,z});
          }
       }
    }
 }
 assert(a==U(N)*N*N&&a==b&&frozen==1&&solved>=1);
 cout<<"trace "<<a<<' '<<b<<' '<<colls<<' '<<traces<<' '<<restored<<' '<<solved<<"\n";
 cerr<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
}
