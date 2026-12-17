// Generate labelled representatives, not necessarily one per isomorphism class.
// With no argument visit all retained root types. Pass a type index to
// process just that work unit, or --types to list the retained indices.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using B=unsigned;
int f(B s){return __builtin_ctz(s);}
int wt(B s){return __builtin_popcount(s);}
B bit(int i){return 1u<<i;}
B low(B s){return s&-s;}
int n=23;
long long calls,solutions;
using Sig=vector<int>;
vector<Sig> signatures;
int squares(int t){return t*(t-1)/2;}
int score(Sig w){int m=0;for(int z:w)m+=squares(wt(z));return m;}
void signatures_rec(Sig& w,int left[4],int m=15){
 if(!left[0]&&!left[1]&&!left[2]&&!left[3]){
  if(score(w)<4 || int(w.size())+5>n)return;
  int p[4]={0,1,2,3};
  do{
   Sig a;
   for(int t:w){int y=0;for(int i=0;i<4;i++)if(t&bit(i))y|=bit(p[i]);a.push_back(y);}
   sort(a.rbegin(),a.rend());if(a>w)return;
  }while(next_permutation(p,p+4));
  signatures.push_back(w);return;
 }
 for(int j=m;j>=1;--j){
  bool ok=true;for(int i=0;i<4;i++)if(j&bit(i))if(!left[i])ok=false;
  if(!ok)continue;
  for(int i=0;i<4;i++)if(j&bit(i))--left[i];
  w.push_back(j);signatures_rec(w,left,j);w.pop_back();
  for(int i=0;i<4;i++)if(j&bit(i))++left[i];
 }
}
struct Graph {
 B A[24]{};
 void join(int i,int j){A[i]|=bit(j);A[j]|=bit(i);}
 int square_count(int x)const{
  int t=0;for(B a=A[x];a;a&=a-1)
   for(B b=a&(a-1);b;b&=b-1)t+=wt(A[f(a)]&A[f(b)])-1;
  return t;
 }
 void output() const{
  string s(1+(n*(n-1)+11)/12,'?');s[0]+=n;
  int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
   if(A[j]&bit(i))s[1+k/6]+=32>>(k%6);
  cout<<s<<'\n';
 }
 // All future edges are between vertices of free degree, and a common
 // neighbour already forbids the edge. The lists can overestimate possibilities.
 bool prepare(B* possible,B& free,int cap,B& available)const{
  free=0;available=0;
  for(int i=0;i<n;i++){
   int d=wt(A[i]);if(d<4)free|=bit(i);
   if(d>0){available|=bit(i);if(square_count(i)>cap)return false;}
  }
  for(int i=0;i<n;i++){
   possible[i]=0;
   if(!(free&bit(i)))continue;
   B cannot=A[i]|bit(i);
   for(B z=A[i];z;z&=z-1)cannot|=A[f(z)];
   possible[i]=free&~cannot;
   if(wt(possible[i])+wt(A[i])<4)return false;
  }
  // A forced six-cycle with no available diagonal.
  for(B mask=available;mask;mask&=mask-1){
   int x=f(mask);
   for(B pair=A[x];pair;pair&=pair-1){
    int i=f(pair);
    for(B q=pair&(pair-1);q;q&=q-1){
     int j=f(q);
     B L=A[i]&~(A[j]|possible[j]);
     B R=A[j]&~(A[i]|possible[i]);
     if(!L||!R)continue;
     B other=(available&~(possible[x]|A[x]|bit(x)));
     for(B u=L;u;u&=u-1)if(A[f(u)]&other){
       B want=A[f(u)]&other;
       for(B v=R;v;v&=v-1)if(A[f(v)]&want)return false;
     }
    }
   }
  }
  return true;
 }
 void fill(int x,B choose,int k,B pick,int cap) const {
    if(!k){
      Graph h=*this;
      for(B t=pick;t;t&=t-1)h.join(x,f(t));
      h.search(cap);return;
    }
    while(wt(choose)>=k){
     int v=f(choose);
     fill(x,choose&~(bit(v)|A[v]),k-1,pick|bit(v),cap);
     for(B t=choose;t;t&=t-1)if(A[f(t)]==A[v])choose^=low(t);
    }
 }
 void search(int cap) const{
   ++calls;
   B pos[24],free,active;
   if(!prepare(pos,free,cap,active))return;
   if(!free){++solutions;output();return;}
   B frontier=active&free;
   if(!frontier)return;
   int best=100000,i=-1;
   for(B s=frontier;s;s&=s-1){
    int v=f(s),r=4-wt(A[v]),a=wt(pos[v]);
    // Count the possible old and new neighbours with multiplicity.
    int sc=100*r+wt(pos[v]&active);if(a==r)sc=0;
    if(sc<best){best=sc;i=v;}
   }
   fill(i,pos[i],4-wt(A[i]),0,cap);
 }
};
int main(int argc,char**argv){
 if(argc>=3)n=atoi(argv[2]);
 if(n<16 || n>23)return 2;
 int l[4]={3,3,3,3};Sig w;signatures_rec(w,l);
 for(int j=0;j<int(signatures.size());j++){
  Sig v=signatures[j];int k=score(v);
  if(argc>=2 && string(argv[1])!="--types" && string(argv[1])!="--all" && j!=atoi(argv[1]))continue;
  // Reject a dense exposed shore containing the root. For any fixed
  // subset of its four neighbours, including a distance-two vertex
  // changes e(S)-2|S| by its number of selected neighbours minus two.
  bool sparse=true;
  for(int x=0;x<16;++x)if(wt(x)>=2) {
    int t=wt(x);
    for(int z:v)t+=max(0,wt(x&z)-2);
    if(t>2*wt(x)-2)sparse=false;
  }
  if(!sparse)continue;
  cerr<<"# "<<j<<" score "<<k<<" mask";
  for(auto a:v)cerr<<" "<<a;cerr<<endl;
  if(argc>=2 && string(argv[1])=="--types")continue;
  calls=solutions=0;
  Graph g;for(int v=1;v<=4;v++)g.join(0,v);
  for(int a=0;a<int(v.size());a++)for(int b=0;b<4;b++)if(v[a]&bit(b))g.join(5+a,1+b);
  g.search(k);
  cerr<<"nodes "<<calls<<" solutions "<<solutions<<endl;
 }
}
