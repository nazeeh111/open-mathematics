// Independent orbit check by matching. The search fixes only one phase.
// Centers u_i translate raw orbit labels before digitization. Normalize u_0=0.
#include <array>
#include <bit>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>
using namespace std;
constexpr int N=382, K=5, W=(N+7)/8;
using U=uint64_t;
using Centers=array<int,K>;
struct Pair {int v,w;};
struct Row {U lane[W]{};};
int D[K][N], pw[K];
vector<Pair> cand[K];
bool in[K][N];
int allow[K][K][N]; // no symbol separation on axis j
int avoid[K][K][N]; // neither endpoint in any candidate of axis j
int value[K][N][N]; // max local matching, indexed by offsets to axes +2 and +4
Row col[N], pairSum;
long long totals[46],distinguished[46],matches[46],nCases=0,nBranches=0;
void check(bool ok) {if(!ok) throw runtime_error("disagreement");}
int cyc(int x){return (x%N+N)%N;}
bool related(int v,int w){return v==w || abs(v-w)==1 || abs(v-w)==6;}
int local(const Centers &u,int i){
  return value[i][cyc(u[(i+2)%5]-u[i])][cyc(u[(i+4)%5]-u[i])];
}
void precompute(){
  for(int i=0;i<K;i++){
    pw[i]=i ? 7*pw[i-1]:1;
    for(int v=0;v<N;v++)D[i][v]=7*((pw[i]*v)%N)/N;
  }
  // If distance is >109, no two cyclically adjacent digit bins can contain
  // these points (their union contains at most ceil(2N/7)=110 consecutive points).
  // Directly locate every pair permitting conflict at its unique tight axis.
  for(int v=0;v<N;v++) for(int w=0;w<v;w++){
    int tight=0,axis=-1,maximum=0;
    for(int i=0;i<K;i++){
      int r=(pw[i]*(v-w))%N;
      int dist=min(r,N-r);
      if(dist>=108){++tight;axis=i;}
      maximum=max(maximum,dist);
    }
    if(maximum>109)continue;
    check(tight==1);
    if(related(D[axis][v],D[axis][w])){
      cand[axis].push_back({v,w});
      in[axis][v]=in[axis][w]=true;
    }
  }
  for(int i=0;i<K;i++){
    check(cand[i].size()==9 && count(in[i],in[i]+N,true)==16);
    int A=(i+2)%5,B=(i+4)%5;
    for(int j=0;j<K;j++)for(int d=0;d<N;d++){
      for(int e=0;e<9;e++){
        auto [v,w]=cand[i][e];v=cyc(v-d);w=cyc(w-d);
        if(related(D[j][v],D[j][w]))allow[i][j][d]|=1<<e;
        if(!(in[j][v]||in[j][w]))avoid[i][j][d]|=1<<e;
      }
      if((j==i && d==0) || (j!=i && j!=A && j!=B)) check(allow[i][j][d]==511);
    }
    // Brute force all subsets of the nine available pairs.
    int score[512]={};
    for(int sub=1;sub<512;sub++){
      bool seen[N]={}; bool ok=true;
      for(int e=0;e<9;e++)if(sub>>e&1){
        auto [v,w]=cand[i][e];
        if(seen[v] || seen[w]){ok=false;break;}
        seen[v]=seen[w]=true;
      }
      if(ok)score[sub]=popcount((unsigned)sub);
      else for(int e=0;e<9;e++)if(sub>>e&1)score[sub]=max(score[sub],score[sub^(1<<e)]);
    }
    int three=0;
    for(int a=0;a<N;a++)for(int b=0;b<N;b++){
      int bits=allow[i][A][a]&avoid[i][A][a]&allow[i][B][b]&avoid[i][B][b];
      int m=score[bits];check(m>=3 && m<=8);
      value[i][a][b]=m;
      three+=m==3;
    }
    cout<<"axis "<<i<<" count 3: "<<three<<endl;
  }
}
struct Graph{
  int k=0;
  Pair e[45];
  U touched[N]{},nbhd[45]{};
  void append(int v,int w){
    e[k]={v,w};touched[v]|=U(1)<<k;touched[w]|=U(1)<<k;k++;
  }
  // Exact matching by include/exclude recurrence. Isolated edges are mandatory
  // in maximum matchings. Every leaf edge belongs to some maximum matching.
  U exact(U active){
    U found=0;
    while(active){
      int idx=-1;
      for(U m=active;m;m&=m-1){
        int i=countr_zero(m);
        if(has_single_bit(touched[e[i].v]&active) || has_single_bit(touched[e[i].w]&active)){
          idx=i;break;
        }
      }
      if(idx==-1){
        nBranches++;
        idx=countr_zero(active);
        U take=(U(1)<<idx)|exact(active&~nbhd[idx]);
        U skip=exact(active&(active-1));
        return found|(popcount(take)>=popcount(skip)?take:skip);
      }
      found|=U(1)<<idx;
      active&=~nbhd[idx];
    }
    return found;
  }
};
void resolve(const Centers &u,int expected){
  int sum=0; Graph g;
  for(int i=0;i<K;i++){
    sum+=local(u,i);
    int mask=511;
    for(int j=0;j<K;j++)mask&=allow[i][j][cyc(u[j]-u[i])];
    for(int e=0;e<9;e++)if(mask>>e&1){
      auto [v,w]=cand[i][e];
      g.append(cyc(v+u[i]),cyc(w+u[i]));
    }
  }
  check(sum==expected && sum<20);
  ++totals[sum]; if(local(u,0)==3)++distinguished[sum];
  for(int i=0;i<g.k;i++)g.nbhd[i]=g.touched[g.e[i].v]|g.touched[g.e[i].w];
  U cert=g.exact((U(1)<<g.k)-1);
  int size=popcount(cert);++matches[size];
  check(size>=20);
  bool used[N]={};
  for(;cert;cert&=cert-1){
    auto [v,w]=g.e[countr_zero(cert)];
    check(v!=w && !used[v] && !used[w]); used[v]=used[w]=true;
    for(int j=0;j<K;j++)check(related(D[j][cyc(v-u[j])],D[j][cyc(w-u[j])]));
  }
}
void scan(){
  // Scan u1,u2,u3,u4. Pack eight independent sums per uint64_t. Each lane
  // holds 0..40. Adding 128-20 sets the high bit iff the sum is at least 20.
  // All lanes stay in [0,255], so no carry can cross lane boundaries.
  constexpr U ones=0x0101010101010101ULL, high=ones*128;
  for(int a=0;a<N;a++){
    for(int c=0;c<N;c++){
      col[c]=Row{};
      for(int d=0;d<N;d++)
        col[c].lane[d/8]|=U(local({0,a,0,c,d},4))<<(8*(d%8));
    }
    for(int b=0;b<N;b++){
      pairSum=Row{};
      for(int d=0;d<N;d++){
        Centers u{0,a,b,0,d};
        pairSum.lane[d/8]|=U(local(u,0)+local(u,2))<<(8*(d%8));
      }
      for(int c=0;c<N;c++){
        Centers u{0,a,b,c,0};
        int s=local(u,1)+local(u,3);
        nCases+=N;
        if(s>=11)continue; // other three axes give at least 9
        U fixed=ones*(128-20+s);
        for(int w=0;w<W;w++){
          U lanes=pairSum.lane[w]+col[c].lane[w]+fixed;
          U left=high&~lanes;
          if(w==W-1)left&=0x0000ffffffffffffULL;
          while(left){
            int shift=countr_zero(left)/8;
            u[4]=8*w+shift;check(u[4]<N);
            resolve(u,int((lanes>>(shift*8))&255)-108);
            left&=left-1;
          }
        }
      }
    }
    if((a+1)%64==0)cout<<"completed "<<a+1<<"/"<<N<<endl;
  }
  check(nCases==1LL*N*N*N*N);
}
int main(){
  precompute();
  scan();
  cout<<"normalized phases "<<nCases<<" branch steps "<<nBranches<<endl;
  for(int s=15;s<20;s++)cout<<s<<" all "<<totals[s]<<" axis0=3 "<<distinguished[s]<<endl;
  for(int s=0;s<46;s++)if(matches[s])cout<<"matched "<<s<<" count "<<matches[s]<<endl;
}
