#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>

#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using Mask=unsigned;
using Row=array<Mask,6>;

static int pc(Mask x){return __builtin_popcount(x);}
static int ct(Mask x){return __builtin_ctz(x);}
array<Mask,16> inc,word;
// The three coordinates are indexed by the missing mark.
array<Mask,3> localEvents{};
array<int,3> extra{};
int best[7][7][7]{};
long long nodes=0;
int maxTriple=0, maxCount=0;
// graph[i] consists of the positions of women still fresh for i.
void visit(Row graph,Row last, int a,int b,int c, int cost){
 ++nodes;
 assert(a<=15 && c>=1 && c<=5 && 2*b<=3*(a+c-2));
 int full=1+a+b+c;
 maxTriple=max(maxTriple,c);
 maxCount=max(maxCount,full);
 int h=full-7-extra[0]-extra[1]-extra[2];
 assert(h>=1);
 int &cap=best[extra[0]][extra[1]][extra[2]];
 cap=max(cap,h);
 if(cost>=29)return;
 Row cycle{};
 auto extend=[&](auto&&self,int root,int i,Mask support,int k,Mask preds)->void{
   cycle[k-1]=i;preds|=last[i];
   Mask nxt=graph[i];
   if(nxt>>root&1u){
      // Keep a least representative modulo commuting disjoint moves.
      bool use=true;
      for(int j=a-1;j>=3 && !(word[j]&support);--j)if(word[j]>support){use=false;break;}
      if(use){
        Row g=graph,L=last;
        for(Mask u=support;u;u&=u-1)L[ct(u)]=preds|(1u<<a);
        word[a]=support;
        if(k==2){
          unsigned x=1u<<root,y=1u<<i;
          for(int j=0;j<6;++j)if(bool(g[j]&x)!=bool(g[j]&y))g[j]^=x|y;
        }else{
          for(int j=0;j<6;++j)g[j]&=~support;
          for(int j=0;j<k;++j)
            for(int r=0;r<6;++r)g[r]|=((graph[r]>>cycle[(j+1)%k])&1u)<<cycle[j];
        }
        for(int j=0;j<6;++j)g[j]&=~(1u<<j);
        const Mask N=((1u<<a)-1)^preds;
        inc[a]=N;int gain=0;
        for(Mask x=N;x;x&=x-1)gain+=pc(inc[ct(x)]&N);
        // Two-unit new ideals correspond to the new singleton and
        // its incomparable pairs in that four-man subhistory.
        if(N&7u){
          assert(pc(N&7u)==1);
          int d=ct(N&7u), delta=1+pc(localEvents[d]&N);
          extra[d]+=delta;
          assert(extra[d]<=6);
          localEvents[d]|=1u<<a;
          visit(g,L,a+1,b+pc(N),c+gain,cost+k);
          localEvents[d]^=1u<<a;
          extra[d]-=delta;
        }else visit(g,L,a+1,b+pc(N),c+gain,cost+k);
      }
   }
   for(Mask opt=nxt&~support&~((2u<<root)-1);opt;opt&=opt-1)
     self(self,root,ct(opt),support|(opt&-opt),k+1,preds);
 };
 for(int i=0;i<5;++i)extend(extend,i,i,1u<<i,1,0);
}
int main(){
 Row graph{},last{};
 for(int i=0;i<6;++i)graph[i]=63u^(3u<<(i&~1)),last[i]=1u<<(i/2);
 for(int i=0;i<3;++i){
   inc[i]=(1u<<i)-1;word[i]=3u<<(2*i);
 }
 visit(graph,last,3,3,1,6);
 cout<<"nodes "<<nodes<<"\n";
 cout<<"largest mass "<<maxCount<<" largest triple count "<<maxTriple<<"\n";
 for(int i=0;i<=6;i++)for(int j=i;j<=6;j++)for(int k=j;k<=6;k++){
   int h=best[i][j][k];
   if(h)cout<<i<<" "<<j<<" "<<k<<" "<<h<<"\n";
   for(const auto &v:array<array<int,3>,5>{{{i,k,j},{j,i,k},{j,k,i},{k,i,j},{k,j,i}}})
     assert(h==best[v[0]][v[1]][v[2]]);
 }
}
