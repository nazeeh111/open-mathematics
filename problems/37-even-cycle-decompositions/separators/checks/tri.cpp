/* Search at an ordered triangle. Read graph6 of simple quartic graphs. */
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
#include <cassert>
#include <random>
#include <numeric>
#include <stdexcept>
using namespace std;
using U=uint32_t;using W=uint64_t;
int pop(U x){return __builtin_popcount(x);}
int first(U x){return __builtin_ctz(x);}
struct Graph{
 int n; U a[22]{};
 Graph(string g):n(g[0]-63){
  if(n<5||n>16)throw runtime_error("n");
  int t=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,t++)if((g[1+t/6]-63)&(32>>(t%6)))a[i]|=1<<j,a[j]|=1<<i;
  for(int i=0;i<n;i++)if(pop(a[i])!=4)throw runtime_error("d");
 }
 vector<U> triples()const{
  vector<U> ts;
  for(int i=0;i<n;i++)for(U b=a[i]&~((2<<i)-1);b;b&=b-1){
    int j=first(b);
    for(U c=a[i]&a[j]&~((2<<j)-1);c;c&=c-1)ts.push_back((1<<i)|(1<<j)|(1<<first(c)));
  }
  return ts;
 }
 bool four()const{
  U V=(1<<n)-1;
  // Check every independent triple. When a smaller separator or a nonindependent triple exists, also check triples generally.
  for(int i=2;i<n;i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++){
   U p=(1<<i)|(1<<j)|(1<<k);
   U rest=V^p;U seen=rest&-rest,pending=seen;
   while(pending&&seen!=rest){
    int u=first(pending);pending&=pending-1;
    U z=a[u]&rest&~seen;seen|=z;pending|=z;
   }
   if(seen!=rest)return false;
  }
  return true;
 }
 bool atom()const {
  U edges[1<<15]={};
  U z=(1<<(n-1))-1;
  for(U m=1;m<z;m++){
    int i=first(m);
    U t=m&(m-1);
    edges[m]=edges[t]+pop(a[i]&t);
    if(t && edges[m]+2>=2U*pop(m))return false;
  }
  return true;
 }
};
const int N=19,M=36;
struct Tests {
 int s,n,h[N][4]{},vtx[M][2]{},pos[M][2]{},signs[M]{},l=1,nb,rows;
 vector<U> keys;
 vector<array<W,10>> db;
 vector<W> parity;
 U rng;
 Tests(const Graph&g,U tri):s(g.n-3),n(g.n),rng(1234577+tri*751){
  int idx[N],d[N]{},c[N],j=0;
  for(int t=0;t<2;t++)for(int i=0;i<n;i++)if(((tri>>i)&1)==t)idx[i]=j++;
  iota(c,c+n,0);
  int m=0,u=0;
  for(int y=1;y<n;y++)for(int x=0;x<y;x++)if((g.a[x]>>y&1)&&(!(tri>>x&1)||!(tri>>y&1))){
   int a=idx[x],b=idx[y];
   vtx[m][0]=a;vtx[m][1]=b;pos[m][0]=d[a];pos[m][1]=d[b];h[a][d[a]++]=m;h[b][d[b]++]=m;
   int p=c[a],q=c[b];if(p!=q)replace(c,c+n,q,p);else signs[m]=1<<(u++);
   ++m;
  }
  if(m!=2*s+3||u!=s+1)throw runtime_error("bad interior");
  for(int i=0;i<s;i++)l*=3;
  nb=1<<s; rows=(nb+63)/64;
  db.resize(rows);
  for(int i=0;i<128;i++){W w=0;for(int x=0;x<64;x++)if(__builtin_parity((i&63)&x)^(i>>6))w|=1ULL<<x;parity.push_back(w);}
 }
 W val(U x,U block)const{
  int z=(x>>s)&1;x^=z?((1<<s)-1):0u;
  return parity[(x&63)|((__builtin_parity((x>>6)&block)^z)<<6)];
 }
 W miss(U j) const{
  auto &d=db[j];
  W b0=d[0]&d[4]&d[6]&d[9]; // 001
  W b1=d[1]&d[4]&d[7]&d[8]; // 010
  W b2=d[2]&d[5]&d[6]&d[8]; // 100
  W b3=d[3]&d[5]&d[7]&d[9]; // 111
  W good=(b0&b1)|(b2&b3)|((b0|b1)&(b2|b3));
  W mask=nb<64?(1ULL<<nb)-1:~0ULL;return mask&~good;
 }
 bool ready()const{for(int j=0;j<rows;j++)if(miss(j))return false;return true;}
 bool feed(U key){
  U x=key;U p[N]{};
  for(int v=0;v<s;v++)p[v]=1+x%3,x/=3;
  U left=(1u<<(2*s+3))-1, seen[N]={}, ends[3]={},route[3]={},via[3]={},cycles[N],len=0;
  int ecount=0;
  for(int a=s;a<n;a++)for(int z=0;z<2;z++){
    int e=h[a][z];if(!(left>>e&1))continue;
    U f=0,c=0;int v=a;
    for(;;){
     left^=1u<<e;c^=signs[e];
     int i=vtx[e][0]==v;v=vtx[e][i];if(v>=s)break;
     if(f>>v&1)return false;
     f|=1<<v;e=h[v][pos[e][i]^p[v]];
    }
    if(a==v){
     if(ecount)return false;
     ecount=1;cycles[len++]=c;ends[a-s]=1;
    }else{
     int k=3-(a-s)-(v-s);
     route[k]=c;seen[k]=f;
    }
  }
  while(left){
   int e=first(left),v=vtx[e][0],r=v;U c=0,f=0;
   do{
    if(f>>v&1)return false;f|=1<<v;
    c^=signs[e];left^=1u<<e;int i=vtx[e][0]==v;v=vtx[e][i];e=h[v][pos[e][i]^p[v]];
   }while(v!=r);
   if(left>>e&1)return false;
   cycles[len++]=c;
  }
  if(!ecount)for(int i=0;i<3;i++)via[i]=!(seen[(i+1)%3]&seen[(i+2)%3]);
  bool change=false;
  for(int b=0;b<rows;b++){
   auto&d=db[b];W ok=miss(b);if(!ok)continue;
   for(U j=0;j<len&&ok;j++)ok&=~val(cycles[j],b);
   if(!ok)continue;
   W P[3]={};
   if(!ecount)for(int i=0;i<3;i++)P[i]=val(route[i],b);
   auto put=[&](int k,W w){if(w&~d[k]){change=true;d[k]|=w;}};
   if(!ecount){
    put(0,ok&~P[0]&~P[1]);put(1,ok&~P[0]&P[1]);
    put(2,ok&P[0]&~P[1]);put(3,ok&P[0]&P[1]);
    for(int i=0;i<3;i++)if(via[i]){put(4+2*i,ok&~P[i]);put(5+2*i,ok&P[i]);}
   }else for(int i=0;i<3;i++)if(ends[i]){put(4+2*i,ok);put(5+2*i,ok);}
  }
  if(change)keys.push_back(key);
  return change;
 }
 bool go(){
   // Affine permutation of the ternary words
   U j=rng%l, step=((rng*137)>>3)%l; if(step%3==0)step++;
   for(int i=0;i<l;i++){
    if(feed(j)&&ready())return true;
    j+=step;if(j>=U(l))j-=l;
   }
   return false;
 }
};
int main(int argc,char**argv){
 bool census=argc>=2&&string(argv[1])=="--census";
 bool input=argc>=2&&string(argv[1])=="--input";
 string g;long long tot=0,words=0,bad=0,ng=0;int n=0;
 while(cin>>g){
  Graph G(g);
  if(n!=G.n){n=G.n;cerr<<"n "<<n<<endl;}
  if(n<6)continue;
  auto tri=G.triples();if(tri.empty())continue;
  if(input){U bit;cin>>bit;tri={bit};}
  else {
   if(!G.four()||!G.atom())continue;

   ++ng;
  }
  for(U p:tri){
   tot++;if(census){cout<<g<<" "<<p<<"\n";continue;}
   Tests t(G,p);bool ok=t.go();
   if(!ok){
    ++bad;cerr<<"BAD "<<g<<" "<<p;
    for(int i=0;i<t.rows;i++)if(t.miss(i))cerr<<" "<<i<<"/"<<hex<<t.miss(i)<<dec;
    cerr<<endl;
   }
   words+=t.keys.size();
   cout<<g<<" "<<p<<" "<<(ok?1:0)<<" "<<t.keys.size();for(U k:t.keys)cout<<" "<<k;cout<<"\n";
   if(tot%16384==0){cerr<<tot<<" roots, "<<words<<" words "<<bad<<" bad"<<endl;cout.flush();}
  }
 }
 cerr<<ng<<" graphs, "<<tot<<" roots, "<<words<<" words "<<bad<<" bad"<<endl;
}
