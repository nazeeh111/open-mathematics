// See verification.md for the extraction and build commands.
// Include just the verifier functions. The original main is tested separately.
#include "cover-functions.inc"
#ifdef NDEBUG
#error "The boundary tests require assertions."
#endif
#include <cassert>
#include <set>
#include <map>
#include <vector>
#include <cmath>
#include <bitset>

int main(){
  (void)&visit; // Exercised by the separate full-tree replay.
  prepare();
  std::array<int,20> J{};
  J[0]=7;
  for(int i=0;i<3;++i)for(int j=0;j<3;++j)J[1+3*i+j]=(7^(1<<j))|(8<<i);
  for(int i=0;i<10;++i)J[i+10]=63^J[i];
  assert(std::set<int>(J.begin(),J.end()).size()==20);
  for(int i=0;i<20;++i){
    std::set<int> expected;
    for(int j=0;j<20;++j)if(std::bitset<6>(J[i]&J[j]).count()==2)expected.insert(j);
    assert(expected==std::set<int>(near[i].begin(),near[i].end()));
  }
  // Generate all support images by physically permuting the zero patterns.
  std::map<Mask,int> want;
  std::array<int,3> rr{0,1,2},cc=rr;
  int cards[4]={};
  do{do{
    for(int tr=0;tr<=1;++tr)for(int kind=1;kind<=3;++kind){
      Mask mask=1;
      for(int i=0;i<3;++i)for(int j=0;j<3;++j){
        int r=tr?cc[j]:rr[i],c=tr?rr[i]:cc[j];
        bool live=kind==1 || (kind==2?(r==0||c!=0):(r!=2||c!=2));
        bool co=kind==2?(r!=0&&c!=0):kind==3&&(r!=2&&c!=2);
        if(live)mask|=1u<<(1+3*i+j);
        if(co)mask|=1u<<(11+3*i+j);
      }
      want[mask]=kind;
    }
  }while(std::next_permutation(cc.begin(),cc.end()));}while(std::next_permutation(rr.begin(),rr.end()));
  assert(want.size()==28);
  for(Mask m=0;m<type.size();++m){
    auto it=want.find(m);
    assert(type[m]==(it==want.end()?0:it->second));
    if(!type[m])continue;
    ++cards[type[m]];
    for(auto sign:{-1,1}){
      Box b{};
      b[0]={N,N};
      for(int i=1;i<20;++i) b[i]=(m>>i)&1 ?
        Range{sign*(L+1),sign*(L+1)} : Range{-S,S};
      assert(local(b)==type[m]);
      for(int i=1;i<20;++i){
        auto y=b; Z edge=(m>>i)&1 ? L : (S+1);
        y[i]={sign*edge,sign*edge};
        assert(local(y)==0);
      }
    }
  }
  assert(cards[1]==1&&cards[2]==18&&cards[3]==9);
  std::cout<<"All 20 neighbor lists, 1048576 patterns, 28 supports and both signed thresholds passed.\n";
  // Reconstruct the rounded intersection explicitly as a union of two pieces.
  auto brute=[](Z n){Z k=(Z)std::sqrt((long double)n);while(k*k>n)--k;while((k+1)*(k+1)<=n)++k;return k;};
  Z probes=0;
  for(Z x=-10;x<=10;++x)for(Z y=x;y<=10;++y)
   for(Z lo=0;lo<=100;++lo)for(Z hi=lo;hi<=100;++hi){
    Range r{x,y}; Range q=square(r);
    if(lo<q.lo||hi>q.hi)continue;
    Z a=brute(lo),b=brute(hi);if(b*b<hi)++b;
    Z u=100,v=-100;
    for(Z k=x;k<=y;++k)if(a<=std::abs(k)&&std::abs(k)<=b){u=std::min(u,k);v=std::max(v,k);}
    bool ok=lift(r,{lo,hi});
    assert(ok==(u<=v));if(ok)assert(r.lo==u&&r.hi==v);
    ++probes;
   }
  for(Z j=0;j<=N;++j){
    Z s=j*j;
    assert(root(s)==j);
    if(j)assert(root(s-1)==j-1);
    if(j<N)assert(root(s+1)==(j==0?1:j));
    for(Z k:{j*N,j*N-1,j*N+1,-j*N,-j*N+1,-j*N-1}){
      Z f=floorN(k);assert(f*N<=k&&k<(f+1)*N);
    }
  }
  std::cout<<probes<<" interval lifts and all integer-square boundary cases passed.\n";
  Box init;
  init.fill({-N,N});init[0]={N,N};init[1].lo=740000;
  for(int i:{2,3,4,7})init[i].lo=0;
  // Enclose the true irrational coordinates for the three ordered models.
  // Retain both signs of cofactor entries until constrained by the identities.
  for(int model=1;model<=3;model++){
    Box b=init;
    Range a{745355,745356},mid{790569,790570},c{838525,838526},zero{0,0};
    for(int i=0;i<3;++i)for(int j=0;j<3;++j){
      Range e=model==1?a:model==2?(i==0?Range{N,N}:j==0?zero:mid):
        ((i==2&&j==2)?zero:i==2||j==2?mid:c);
      b[1+3*i+j]=e;
    }
    assert(contract(b));
    assert(local(b)==model);
  }
  std::cout<<"A, B and C equality enclosures survive actual interval contraction.\n";
  return 0;
}
