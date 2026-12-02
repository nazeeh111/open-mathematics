// One arbitrary man, five circular men. Enumerate all histories from the identity.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

constexpr int n=6, all=(1<<n)-1;
using Row=std::array<int,n>;
using Counts=std::array<unsigned short,1<<n>;
struct Move { int vertex, support; };
struct Vertex { Row p, owner; int height; std::vector<Move> next, previous; };

std::vector<Vertex> vertices;
std::vector<Counts> envelope;
std::vector<std::map<Counts,std::vector<int>>> memo;
int best=0;
long long expanded=0;
std::vector<int> path,bestPath;

unsigned short updated(const Counts &source,int s,int moved) {
    unsigned result=source[s&~moved]+((s&moved)==moved ? source[s] : 0);
    assert(result<=65535);
    return result;
}

void search(int v,int visited,const Counts &weights) {
    auto &masks=memo[v][weights];
    for(int old:masks) if((old&~visited)==0) return;
    masks.erase(std::remove_if(masks.begin(),masks.end(),[&](int x){return (visited&~x)==0;}),masks.end());
    masks.push_back(visited);
    ++expanded;
    if(v==0) {
        int value=std::accumulate(weights.begin(),weights.end(),0);
        if(value>best) {best=value;bestPath=path;}
        return;
    }
    for(auto [u,moved]:vertices[v].previous) {
        int earlier=1<<vertices[u].p[0];
        if((moved&1) && (visited&earlier)) continue;
        unsigned ceiling=0;
        for(int s=0;s<=all;++s)
            ceiling+=weights[s]*updated(envelope[u],s,moved);
        if(ceiling<=unsigned(best)) continue;
        Counts previous{};
        for(int s=0;s<=all;++s) {
            previous[s&~moved]+=weights[s];
            if((s&moved)==moved) previous[s]+=weights[s];
        }
        path.push_back(u);search(u,visited|earlier,previous);path.pop_back();
    }
}

int main() {
    Row p{};
    std::iota(p.begin(),p.end(),0);
    do {
        Vertex v{p,{},0,{},{}};
        for(int i=0;i<n;++i) {
            v.owner[p[i]]=i;
            if(i) v.height+=(p[i]-i+n)%n;
        }
        vertices.push_back(v);
    } while(std::next_permutation(p.begin(),p.end()));
    const int count=vertices.size();
    for(int u=0;u<count;++u) for(int v=0;v<count;++v) {
        const Row &a=vertices[u].p,&b=vertices[v].p;
        int mask=0;
        bool possible=true;
        for(int i=0;i<n;++i) if(a[i]!=b[i]){
            mask|=1<<i;
            if(i && (b[i]-i+n)%n <= (a[i]-i+n)%n) possible=false;
        }
        if(!possible || !mask) continue;
        int cycle=0, i=__builtin_ctz(unsigned(mask));
        while(!(cycle&(1<<i))){cycle|=1<<i;i=vertices[u].owner[b[i]];}
        if(cycle!=mask) continue;
        vertices[u].next.push_back({v,mask});vertices[v].previous.push_back({u,mask});
    }
    envelope.resize(count);
    envelope[0].fill(1);
    std::vector<int> order(count);
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[](int a,int b){return vertices[a].height<vertices[b].height;});
    for(int u:order) for(auto [v,moved]:vertices[u].next)
        for(int s=0;s<=all;++s) envelope[v][s]=std::max(envelope[v][s],updated(envelope[u],s,moved));
    std::sort(order.begin(),order.end(),[](int a,int b){return envelope[a][all]>envelope[b][all];});
    memo.resize(count);
    for(int v:order) {
        // A fixed-men-only extension cannot revisit a partner of the free man.
        if(std::any_of(vertices[v].next.begin(),vertices[v].next.end(),
                       [](Move e){return !(e.support&1);})) continue;
        if(envelope[v][all]<=best) continue;
        Counts weights{};weights[all]=1;
        path={v};search(v,1<<vertices[v].p[0],weights);
    }
    std::cout<<"maximum "<<best<<" explored "<<expanded<<"\npath";
    for(auto it=bestPath.rbegin();it!=bestPath.rend();++it) {
        std::cout<<" ";
        for(int w:vertices[*it].p) std::cout<<w;
    }
    std::cout<<"\n";
}
