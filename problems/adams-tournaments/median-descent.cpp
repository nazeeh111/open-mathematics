// Shortest distance to a transitive tournament, with and without strict descent.
#include "tournament_canonical.hpp"
#include <cstdlib>
#include <iostream>
#include <set>

using Cost = std::array<int,3>;
Cost measure(const Graph& g,int n) {
    const unsigned full=(1u<<n)-1;
    int paths[9][9]{};
    for(int s=0;s<n;++s) {
        auto visit=[&](auto&& self,int v,unsigned left)->void {
            ++paths[s][v];
            for(unsigned bits=g[v]&left;bits;bits&=bits-1) {
                int w=__builtin_ctz(bits);
                self(self,w,left^(1u<<w));
            }
        };
        visit(visit,s,full^(1u<<s));
    }
    Graph down{};
    for(int u=0;u<n;++u) for(int v=0;v<n;++v)
        if((g[u]>>v&1) && paths[u][v]-1<paths[v][u]) down[u]|=1u<<v;
    // Channels: unrestricted order; zero backward descents; at least one.
    std::array<Cost,512> dp{};
    dp[0]={0,0,100};
    for(unsigned mask=1;mask<=full;++mask) {
        Cost best{100,100,100};
        for(unsigned bits=mask;bits;bits&=bits-1) {
            int v=__builtin_ctz(bits);
            unsigned rest=mask^(1u<<v);
            int cost=pop(g[v]&rest);
            const auto& prev=dp[rest];
            best[0]=std::min(best[0],prev[0]+cost);
            if(down[v]&rest) best[2]=std::min(best[2],prev[0]+cost);
            else {
                best[1]=std::min(best[1],prev[1]+cost);
                best[2]=std::min(best[2],prev[2]+cost);
            }
        }
        dp[mask]=best;
    }
    return dp[full];
}

int main(int argc,char** argv) {
    int limit=argc==2?std::atoi(argv[1]):8;
    if(limit<3||limit>9)return 1;
    std::vector<Graph> graphs(1);
    for(int n=2;n<=limit;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        int cyclic=0,oneBad=0,allBad=0;
        for(auto g:graphs) for(unsigned mask=0;mask<(1u<<(n-1));++mask) {
            Graph h=g;
            h[n-1]=mask;
            for(int i=0;i<n-1;++i) if(!(mask>>i&1)) h[i]|=1u<<(n-1);
            if(!seen.insert(canonical(h,n)).second)continue;
            next.push_back(h);
            if(n<3)continue;
            auto d=measure(h,n);
            if(d[0]==0)continue;
            ++cyclic;
            bool witness=false;
            if(d[0]==d[1])witness=(++oneBad==1);
            if(d[0]<d[2])witness=(++allBad==1)||witness;
            if(witness){
                std::cout<<"example "<<n<<" costs "<<d[0]<<" "<<d[1]<<" "<<d[2]<<" rows";
                for(int i=0;i<n;++i)std::cout<<" "<<h[i];
                std::cout<<std::endl;
            }
        }
        graphs.swap(next);
        if(n>=3)std::cout<<n<<" cyclic "<<cyclic<<" some failing optimum "<<oneBad
                         <<" every optimum failing "<<allBad<<std::endl;
    }
}
