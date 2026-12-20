// Recount each reversed tournament by exact supports instead of an arc update.
// The only input is the three sequences of outgoing masks in extreme-count.txt.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
#include <chrono>
using std::array;
using U = unsigned;
using Z = int64_t;
using Graph = array<U,20>;
static inline U b(int v) { return 1u<<v; }
static inline int idx(U m) { return __builtin_ctz(m); }

// Renumber so old tail is vertex 0. Count all cycles as paths on a fixed
// vertex support from the LEAST member to each possible last vertex.
// Pull from all correctly oriented penultimate vertices, closing at the least.
// Count cycles using the new arc separately by their last vertex before 0.
struct Result { Z all, closing; };
Result count(int n, Graph A, int oldtail=-1, int oldhead=-1) {
  if (oldtail!=-1) {
    assert(A[oldtail]&b(oldhead));
    A[oldtail] ^= b(oldhead);
    A[oldhead] |= b(oldtail);
  }
  auto phi=[=](int v){if(oldtail==-1) return v; return v==0 ? oldtail : v==oldtail ? 0 : v;};
  Graph in={};
  for(int i=0;i<n;++i) for(int j=0;j<n;++j)
    if(A[i]&b(j)) in[phi(j)] |= b(phi(i));
  static std::vector<Z> paths(20*b(20));
  Z cycles=0, usesNew=0;
  int newTail=phi(oldhead);
  // Only entries with v in S will ever be read.
  for(U S=1;S<b(n);++S) {
    int first=idx(S);
    Z* current=paths.data()+S*n;
    U others=S&(S-1);
    current[first]=others==0;
    for(U T=others;T;T&=T-1) {
      int v=idx(T);
      const Z *sub=paths.data()+(S^b(v))*n;
      Z w=0;
      for(U preds=S&in[v];preds;preds&=preds-1) w+=sub[idx(preds)];
      current[v]=w;
      if((in[first]&b(v)) && (others&(others-1))) {
        cycles+=w;
        if(!first && v==newTail) usesNew+=w;
      }
    }
  }
  return {cycles,usesNew};
}

// Sum over all permitted starting points at once on the full support.
array<Z,20> fromSet(int n, Graph A, U starts) {
  Graph in={};
  for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(A[i]&b(j)) in[j]|=b(i);
  array<Z,20> totals={};
  std::vector<Z> paths(n*b(n));
  for(U S=1;S<b(n);++S) {
    if(!(starts&S)) continue;
    for(U T=S;T;T&=T-1) {
      int v=idx(T);
      U R=S^b(v);
      Z w=(R==0);
      for(U P=R&in[v];P;P&=P-1) w+=paths[R*n+idx(P)];
      paths[S*n+v]=w;
      totals[v]+=w;
    }
  }
  return totals;
}

int main() {
  auto started=std::chrono::steady_clock::now();
  std::string tag;
  int n=0,g=0;
  while(std::cin>>tag) {
    if(tag=="order") { std::cin>>n; ++g; continue; }
    if(tag!="rows") continue;
    assert(n==19 || n==20);
    Graph A={};
    for(int i=0;i<n;++i) {
      std::cin>>A[i];
      assert(std::cin && A[i]<b(n) && !(A[i]&b(i)));
      for(int j=0;j<i;++j) assert(((A[i]>>j)^(A[j]>>i))&1);
    }
    if(g==1) {
      Graph rev={};
      for(int i=0;i<n;++i) rev[i]=(b(n)-1)^(A[i]|b(i));
      for(U u:{127u,191u}) {
        auto entry=fromSet(n,A,u);
        auto exit=fromSet(n,rev,(b(n)-1)^u);
        for(int v=0;v<n;++v)
          std::cout<<"paths "<<u<<" "<<v<<" "<<entry[v]<<" "<<exit[v]<<std::endl;
      }
    }
    auto orig=count(n,A);
    std::cout<<"base "<<g<<" "<<orig.all<<std::endl;
    int done=0;
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(A[i]&b(j)) {
      auto flipped=count(n,A,i,j);
      std::cout<<"swap "<<g<<" "<<i<<" "<<j<<" "<<flipped.all<<" "<<flipped.closing<<std::endl;
      if(++done%40==0 || done==1) {
        auto dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-started);
        std::cerr<<"graph "<<g<<" done "<<done<<" elapsed "<<dt.count()<<" s\n";
      }
    }
  }
  assert(g==3);
}
