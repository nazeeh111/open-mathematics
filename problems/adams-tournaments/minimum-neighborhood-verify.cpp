// Independently count all simple paths with one fixed endpoint, in each orientation.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr int n=20;
using Graph=std::array<unsigned,n>;
using Count=std::int64_t;

std::array<Count,n> endpoints(const Graph& out,int start) {
    std::array<int,n-1> vertex{};
    for(int i=0,j=0;i<n;++i) if(i!=start) vertex[j++]=i;
    std::array<unsigned,n-1> predecessors{};
    for(int i=0;i<n-1;++i) for(int j=0;j<n-1;++j)
        if((out[vertex[i]]>>vertex[j])&1) predecessors[j]|=1u<<i;
    const unsigned limit=1u<<(n-1);
    std::vector<Count> dp(static_cast<std::size_t>(limit)*(n-1));
    std::array<Count,n> counts{};
    for(unsigned S=1;S<limit;++S) for(unsigned ends=S;ends;ends&=ends-1) {
        int j=__builtin_ctz(ends);
        unsigned prev=S^(1u<<j);
        Count value=!prev && (out[start]&(1u<<vertex[j]));
        for(unsigned bits=prev&predecessors[j];bits;bits&=bits-1)
            value+=dp[static_cast<std::size_t>(prev)*(n-1)+__builtin_ctz(bits)];
        dp[static_cast<std::size_t>(S)*(n-1)+j]=value;
        counts[vertex[j]]+=value;
    }
    return counts;
}

int main() {
    // Consecutive numerical labels within B and H point from small to large.
    Graph out{}, dual{};
    for(int u=0;u<n;++u) for(int v=u+1;v<n;++v) {
        bool forward;
        if(v<7) forward=(v-u<=3);
        else if(u<7) forward=(v<11);
        else forward=true;
        if(forward) out[u]|=1u<<v;
        else out[v]|=1u<<u;
    }
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(out[i]&(1u<<j))dual[j]|=1u<<i;
    constexpr int x=19;
    auto from=endpoints(out,x), to=endpoints(dual,x);
    std::cout<<"tail head gained lost change\n";
    for(int i=0;i<x;++i) {
        bool outgoing=(out[x]>>i)&1;
        Count gained=(outgoing?from[i]:to[i])-1;
        Count lost=outgoing?to[i]:from[i];
        std::cout<<(outgoing?x:i)<<' '<<(outgoing?i:x)<<' '<<gained<<' '<<lost<<' '<<gained-lost<<'\n';
        if(gained<lost)return 1;
    }
    auto f=endpoints(out,0),r=endpoints(dual,0);
    std::cout<<"other edge 0 1 "<<f[1]-1<<' '<<r[1]<<' '<<f[1]-1-r[1]<<'\n';
    return f[1]-1<r[1]?0:1;
}
