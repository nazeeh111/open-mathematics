// Exhaust all triangulations, all legal oriented barriers and all most
// restrictive labels. Check the lemma by literal subsets and components.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using T=array<int,3>;
using Tri=vector<T>;
constexpr int N=12;
vector<Tri> all(int l,int r){
    if (r==l+1) return {Tri{}};
    vector<Tri> out;
    for(int k=l+1;k<r;k++) for(auto x:all(l,k)) for(auto y:all(k,r)){
        Tri z=x; z.insert(z.end(),y.begin(),y.end());
        z.push_back({l,k,r});out.push_back(z);
    }
    return out;
}
struct Edge { int x,y,first,second; };
struct Check {
  int n; vector<Edge> E;
  int mask[N]={}, adj[N]={}, assigned[N]={}, ring[N][N]={}, out[N]={};
  bool stopped[2*N]={};
  long long checked=0,require_nonempty=0;
  void init(Tri tris){
    for(int t=0;t<n-2;t++) for(int j=0;j<3;j++){
        int x=tris[t][j],y=tris[t][(j+1)%3];
        mask[t]|=1<<x;
        adj[x]|=1<<y; adj[y]|=1<<x;
        if (x>y)swap(x,y);
        auto e=find_if(E.begin(),E.end(),[&](const Edge& p){return p.x==x&&p.y==y;});
        if (e==E.end()) E.push_back({x,y,t,-1});
        else e->second=t;
    }
    for(int x=0;x<n;x++){
        int k=0;
        for(int j=1;j<n;j++){
            int y=(x+j)%n;
            if(adj[x]&(1<<y))ring[x][y]=1<<(k++);
        }
        out[x]=1|(1<<(k-1));
    }
  }
  bool check(){
    checked++;
    int allowed=0,weak=0,parent[N],piece[N]={},free=0;
    for(int x=0;x<n;x++)if(assigned[x]){
        allowed|=1<<x;
        if (__builtin_popcount((unsigned)assigned[x])==1 || assigned[x]==out[x]) weak|=1<<x;
    }
    // Union across every unbarred interior diagonal.
    for(int t=0;t<n-2;t++)parent[t]=t;
    auto rep=[&](int x){while(x!=parent[x]) x=parent[x];return x;};
    for(int i=0;i<(int)E.size();i++){
        Edge e=E[i];
        if(!stopped[i]&&e.second>=0)parent[rep(e.first)]=rep(e.second);
    }
    for(int i=0;i<(int)E.size();i++)if(!stopped[i]&&E[i].second<0)free|=1<<rep(E[i].first);
    int needed=0;
    for(int t=0;t<n-2;t++) {int j=rep(t);piece[j]|=mask[t];needed|=1<<j;}
    if ((needed&~free)==0) return true;
    require_nonempty++;
    for(int sel=allowed;sel;sel=(sel-1)&allowed){
        bool valid=true;
        for(int z=needed;z;z&=z-1){
            int j=__builtin_ctz((unsigned)z);
            if(!(piece[j]&~sel)||(!(piece[j]&sel)&&!(free&(1<<j)))){valid=false;break;}
        }
        if (!valid)continue;
        // Compute induced connected components by graph traversal.
        int left=sel;
        while(left){
            int fringe=left&-left,component=0;
            while(fringe){
                int x=__builtin_ctz((unsigned)fringe);
                component|=1<<x; left&=~(1<<x);fringe=(fringe|adj[x])&left;
            }
            if(__builtin_popcount((unsigned)(component&weak))>1){valid=false;break;}
        }
        if(valid)return true;
    }
    return false;
  }
  void visit(int i){
    if(i==(int)E.size()){if (!check()){cerr<<"counterexample n="<<n<<endl;abort();}return;}
    stopped[i]=false;visit(i+1);
    stopped[i]=true;
    int x=E[i].x,y=E[i].y;
    for(int j=0;j<2;j++,swap(x,y)){
        int b=ring[x][y],a=assigned[x];
        if(a && ((a&(a-1)) || ((a|b)!=out[x] && a!=2*b && b!=2*a)))continue;
        assigned[x]|=b;visit(i+1);assigned[x]=a;
    }
  }
};
int main(){
    for(int n=3;n<=8;n++){
        auto tris=all(0,n-1);
        long long checked=0,nonempty=0;
        for(auto t:tris){Check c;c.n=n;c.init(t);c.visit(0);checked+=c.checked;nonempty+=c.require_nonempty;}
        cout<<"n="<<n<<" triangulations="<<tris.size()<<" legal="<<checked<<" require_nonempty="<<nonempty<<endl;
    }
}
