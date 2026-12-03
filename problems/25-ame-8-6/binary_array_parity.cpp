#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct V{uint64_t a,b;};
array<V,432>w;
array<vector<int>,96> hits;
array<int,6> path;
vector<uint64_t> table(1<<25,0);
uint64_t key(V v){return v.a^(v.b<<15)^(v.b<<43)^v.b;}
size_t idx(uint64_t k){return (k*11400714819323198485ull)>>(64-25);}
void insert(uint64_t k){k+=1;if(!k)abort();auto i=idx(k);while(table[i]&&table[i]!=k)i=(i+1)%(1<<25);table[i]=k;}
bool contains(uint64_t k){k+=1;auto i=idx(k);while(table[i]&&table[i]!=k)i=(i+1)%(1<<25);return table[i]==k;}
int target;
bool walk(V v,int depth){
 if(depth==target-3){
  if(!contains(key(v)))return false;
  for(int i=0;i<432;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)if((w[i].a^w[j].a^w[k].a)==v.a&&(w[i].b^w[j].b^w[k].b)==v.b){for(int j=0;j<depth;j++)cout<<path[j]<<" ";cout<<i<<" "<<j<<" "<<k<<endl;return true;}
  return false;
 }
 if(!v.a&&!v.b)return depth%2==1; // A minimum odd dependency has no proper dependent subset.
 int pos=v.a?__builtin_ctzll(v.a):64+__builtin_ctzll(v.b);
 for(auto i:hits[pos]){
  if(find(path.begin(),path.begin()+depth,i)!=path.begin()+depth)continue;
  path[depth]=i;if(walk({v.a^w[i].a,v.b^w[i].b},depth+1))return true;
 }
 return false;
}
int main(){for(int i=0;i<432;i++){
 cin>>w[i].b>>w[i].a;
 for(int j=0;j<96;j++)if((j<64?w[i].a>>j:w[i].b>>(j-64))&1)hits[j].push_back(i);}
 for(int i=0;i<432;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)insert(key({w[i].a^w[j].a^w[k].a,w[i].b^w[j].b^w[k].b}));
 array<int,4> reps;for(auto &r:reps)if(!(cin>>r)||r<0||r>=432)return 2;
 for(auto v:w)if(!v.a&&!v.b)return 1;
 for(int i=0;i<432;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)if(!(w[i].a^w[j].a^w[k].a)&&!(w[i].b^w[j].b^w[k].b))return 1;
 for(int k:{5,7,9}){target=k;for(int r:reps){path[0]=r;if(walk(w[r],1))return 1;}cout<<"Excluded size "<<k<<endl;}
 cout<<"none"<<endl;}
