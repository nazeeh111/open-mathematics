#ifdef NDEBUG
#error Enable assertions
#endif
constexpr int MaxSpan=33;
// Independent enumeration of candidate classes at spacing five. No external files needed.
// Build: c++ -O3 -std=c++17 words.cc -o words
#include <array>
#include <cassert>
#include <ctime>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
using Poly=vector<int>;
int residue(int n){int r=n%5;return r<0?r+5:r;}
int inverse(int n){assert(n>0&&n<5);return n==1||n==4?n:5-n;}
void strip(Poly& p){while(!p.empty()&&!p.back()) p.pop_back();}
Poly divide(Poly& a,const Poly& b) {
  Poly q; int d=int(a.size())-int(b.size()),ib=inverse(b.back());
  if(d>=0) q.resize(d+1);
  while(a.size()>=b.size()){
    int k=a.size()-b.size(),c=q[k]=residue(a.back()*ib);
    for(int j=0;j<int(b.size());++j) a[k+j]=residue(a[k+j]-c*b[j]);
    strip(a);
  }
  return q;
}
void unit(Poly& a){int c=inverse(a[0]);for(int& x:a)x=residue(x*c);}
string encode(const Poly& a){string r;for(int x:a) r+=char('0'+x);return r;}
pair<string,string> simplify(Poly a,Poly b){
  Poly c=a,d=b;
  while(!d.empty()){divide(c,d);swap(c,d);}
  Poly p=divide(a,c),q=divide(b,c);
  assert(a.empty()&&b.empty()&&p.size()==q.size());
  unit(p);unit(q);assert(p.back()+q.back()==5&&p.back()>=2&&q.back()>=2);
  for(int i=0;i<int(p.size());i++)assert(q[i]==residue(q.back()*p[p.size()-1-i]));
  return {encode(p),encode(q)};
}
// Digit in [0,8] stands for one two-row site.
int u(int a){return a/3-1;}
int v(int a){return a%3-1;}
int dot(int a,int b){return u(a)*u(b)+v(a)*v(b);}
int mass(int a){return dot(a,a);}
struct Pick{int lo,hi,cost;};
vector<Pick> bin[2][5];
using Word=uint64_t;
Word append(Word w,int a){return w*9+a;}
set<pair<string,string>> dirs;
ofstream examples;
struct Search {
  int w;
  int digits[MaxSpan+1]={};
  set<Word> found,reference;
  long long nodes=0,leaves=0,brute=0;
  Search(int span):w(span){digits[0]=8;digits[w]=6;}
  bool check(int until) const {
    for(int lag=1;lag<=until;++lag){
      int c=0;
      for(int j=0;j+lag<=w;++j)c+=dot(digits[j],digits[lag+j]);
      if(c%5)return false;
    }
    return true;
  }
  Word id() const {
    // Ignore fixed endpoints. 9^22 > 2^64; use two base-3 row encodings elsewhere.
    Word key=0;for(int i=1;i<w;i++)key=append(key,digits[i]);return key;
  }
  void record(){
    Poly a,b;
    for(int i=0;i<=w;i++){a.push_back(residue(u(digits[i])));b.push_back(residue(v(digits[i])));}
    auto pq=simplify(a,b);dirs.insert(pq);swap(pq.first,pq.second);dirs.insert(pq);
    examples<<encode(a)<<' '<<encode(b)<<'\n';
    ++count;
    if(w<=9)assert(found.insert(id()).second);
  }
  long long count=0;
  // Direct exhaustive check by filling sites in forward order for short spans.
  void slow(int i,int budget) {
    if(budget<0||budget>2*(w-i))return;
    if(i==w){++brute;if(check(w))reference.insert(id());return;}
    for(int a=0;a<9;a++){digits[i]=a;slow(i+1,budget-mass(a));}
  }
  // Other cases use a lookup on the inner product of the two outer blocks.
  void dfs(int i,int left) {
    ++nodes;
    int high=w-i,open=2*(high+1-i);
    if(left==0 || open<=0){
      assert(left==0);++leaves;
      for(int j=i;j<=high;++j)digits[j]=4;
      if(check(high))record();
      return;
    }
    int pressure=0;
    for(int j=1;j<i;j++)pressure+=dot(digits[j],digits[high+j]);
    int center=(high==i),remaining=open-(center?2:4);
    for(auto opt:bin[center][residue(-pressure)]){
      if(opt.cost>left)break;
      if(left-opt.cost>remaining)continue;
      digits[i]=opt.lo;digits[high]=opt.hi;
      dfs(i+1,left-opt.cost);
    }
  }
  void run(){
    if(w<=9)slow(1,11);
    dfs(1,11);
    if(w<=9) assert(found==reference);
    cout<<w<<" "<<count<<" "<<dirs.size()<<" "<<nodes<<" "<<leaves<<" "<<brute<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
  }
};
int main(){
  for(int mode=0;mode<=1;mode++)for(int cost=0;cost<=4;cost++)
  for(int a=0;a<9;a++)for(int b=0;b<9;b++){
    if(mode&&a!=b)continue;
    if(mass(a)+(mode?0:mass(b))!=cost)continue;
    int change=dot(a,6)+dot(b,8);
    bin[mode][residue(change)].push_back({a,b,cost});
  }
  examples.open("pairs.txt");assert(examples);
  cout<<"span count cumulative_directions nodes leaves short_bruteforce CPU_s"<<endl;
  for(int w=7;w<=MaxSpan;w++) Search(w).run();
  examples.close();assert(examples);
  ofstream out("directions.txt");assert(out);array<int,MaxSpan+1> freq={};
  for(const auto& d:dirs){out<<d.first<<' '<<d.second<<'\n';++freq[d.first.size()-1];}
  out.close();assert(out);
  for(int i=1;i<=MaxSpan;i++)cout<<"degree "<<i<<" "<<freq[i]<<'\n';
}
