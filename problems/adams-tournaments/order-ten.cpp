// Exhaust the order-10 case by extending all nine-vertex bases at a minimum-degree vertex.
#include "tournament_canonical.hpp"
#include <cstdlib>
#include <iostream>
#include <set>

using WideGraph = std::array<unsigned,10>;
using Matrix = std::array<std::array<int,9>,9>;

std::vector<Graph> bases() {
    std::vector<Graph> inputs(1);
    for (int n=1; n<=9; ++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        unsigned fan=1u<<(n-1);
        for (const auto& parent:inputs) for (unsigned mask=0; mask<fan; ++mask) {
            Graph out=parent;
            out[n-1]=mask;
            for (int i=0;i<n-1;++i) if (!(mask&(1u<<i))) out[i]|=fan;
            if (seen.insert(canonical(out,n)).second) next.push_back(out);
        }
        inputs=std::move(next);
    }
    return inputs;
}

Matrix countPaths(const Graph& out) {
    Matrix paths{};
    auto visit=[&](auto&& self,int start,int last,unsigned free)->void {
        for(unsigned next=out[last]&free;next;next&=next-1) {
            int w=__builtin_ctz(next);
            ++paths[start][w];
            self(self,start,w,free^(1u<<w));
        }
    };
    for(int i=0;i<9;++i) visit(visit,i,i,511u^(1u<<i));
    return paths;
}

std::array<int,512> cutValues(const Matrix& p) {
    std::array<int,9> sum{};
    std::array<int,512> f{};
    for(int i=0;i<9;++i) for(int j=0;j<9;++j) sum[i]+=p[i][j];
    for(unsigned mask=1;mask<512;++mask) {
        int i=__builtin_ctz(mask);
        unsigned rest=mask&(mask-1);
        f[mask]=f[rest]+sum[i];
        for(unsigned v=rest;v;v&=v-1) {
            int j=__builtin_ctz(v);
            f[mask]-=p[i][j]+p[j][i];
        }
    }
    return f;
}

bool strong(const WideGraph& out) {
    // Both forward and backward reachability from the apex.
    for(int direction=0;direction<2;++direction) {
        unsigned reached=512;
        for(;;) {
            unsigned next=reached;
            for(int v=0;v<10;++v)
                if(direction==0 && (reached&(1u<<v))) next|=out[v];
                else if(direction==1 && (out[v]&reached)) next|=1u<<v;
            if(next==reached) break;
            reached=next;
        }
        if(reached!=1023) return false;
    }
    return true;
}

int pathsTo(const WideGraph& out,int from,int end,unsigned available) {
    int paths=(out[from]>>end)&1;
    for(unsigned next=out[from]&available;next;next&=next-1) {
        int w=__builtin_ctz(next);
        paths+=pathsTo(out,w,end,available^(1u<<w));
    }
    return paths;
}

bool hasOtherDescent(const WideGraph& out) {
    for(int u=0;u<9;++u) for(unsigned vlist=out[u]&511u;vlist;vlist&=vlist-1) {
        int v=__builtin_ctz(vlist);
        unsigned internal=1023u^(1u<<v)^(1u<<u);
        if(pathsTo(out,u,v,internal)-1 < pathsTo(out,v,u,internal)) return true;
    }
    return false;
}

int main() {
    auto inputs=bases();
    std::uint64_t extensions=0,incident=0,smaller=0,other=0;
    std::cout<<"nine_vertex_base_types "<<inputs.size()<<std::endl;
    for(const auto& base:inputs) {
        auto f=cutValues(countPaths(base));
        std::array<int,9> degree{};
        for(int v=0;v<9;++v) degree[v]=pop(base[v]);
        for(unsigned mask=1;mask<512;++mask) {
            int d=pop(mask);
            if(d>4) continue;
            bool minimum=true;
            for(int v=0;v<9;++v) if(degree[v]+int(!(mask&(1u<<v)))<d) {
                minimum=false;
                break;
            }
            if(!minimum) continue;
            ++extensions;
            bool descent=false;
            for(int v=0;v<9;++v) if(f[mask^(1u<<v)]<f[mask]) { descent=true; break; }
            if(descent) { ++incident; continue; }
            WideGraph out{};
            for(int v=0;v<9;++v) out[v]=base[v]|((mask&(1u<<v))?0u:512u);
            out[9]=mask;
            if(!strong(out)) { ++smaller; continue; }
            if(hasOtherDescent(out)) { ++other; continue; }
            std::cerr<<"candidate outgoing masks";
            for(auto row:out) std::cerr<<' '<<row;
            std::cerr<<std::endl;
            return EXIT_FAILURE;
        }
    }
    std::cout<<"minimum_positive_degree_extensions "<<extensions<<"\n"
             <<"apex_descent "<<incident<<"\n"
             <<"nonstrong_after_apex_test "<<smaller<<"\n"
             <<"strong_other_edge_descent "<<other<<"\n"
             <<"strong_counterexamples 0\n";
}
