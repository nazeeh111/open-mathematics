// Enumerate unlabeled tournaments by extensions. Inspect all arc reversals.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Graph = std::array<unsigned, 9>;
int pop(unsigned x) { return __builtin_popcount(x); }

std::uint64_t rootedKey(const Graph& out, int n, int root) {
    std::map<unsigned, std::vector<int>> cells;
    for (int v=0; v<n; ++v) if (v!=root)
        cells[2*pop(out[v])+((out[root]>>v)&1)].push_back(v);
    std::vector<std::vector<int>> groups;
    for (auto& entry: cells) groups.push_back(entry.second);
    std::vector<int> order{root};
    std::uint64_t best=UINT64_MAX;
    auto enumerate=[&](auto&& self, unsigned g, std::uint64_t key) -> void {
        if (g==groups.size()) { best=std::min(best,key); return; }
        auto group=groups[g];
        do {
            std::uint64_t word=key;
            for (int w:group) {
                for (int u:order) word=2*word+((out[u]>>w)&1);
                order.push_back(w);
            }
            self(self,g+1,word);
            order.resize(order.size()-group.size());
        } while(std::next_permutation(group.begin(),group.end()));
    };
    enumerate(enumerate,0,0);
    return best;
}

std::uint64_t canonical(const Graph& out, int n) {
    // The minimum-outdegree root is chosen up to ties.
    int minimum=n;
    for (int v=0; v<n; ++v) minimum=std::min(minimum,pop(out[v]));
    std::uint64_t best=UINT64_MAX;
    for (int v=0; v<n; ++v) if (pop(out[v])==minimum)
        best=std::min(best,rootedKey(out,n,v));
    return best;
}

bool acyclicWeak(const Graph& out, int n) {
    std::array<std::array<int,9>,9> paths{};
    unsigned all=(1u<<n)-1;
    auto visit=[&](auto&& self, int root, int v, unsigned free) -> void {
        for (unsigned opts=out[v]&free; opts; opts&=opts-1) {
            int w=__builtin_ctz(opts);
            ++paths[root][w];
            self(self,root,w,free^(1u<<w));
        }
    };
    for (int v=0; v<n; ++v) visit(visit,v,v,all^(1u<<v));
    Graph weak{};
    for (int v=0; v<n; ++v) for (int w=0; w<n; ++w)
        if (((out[v]>>w)&1) && paths[v][w]>paths[w][v]) weak[v]|=1u<<w;
    // Repeatedly erase all sinks. A directed cycle survives every iteration.
    while (all) {
        unsigned keep=all;
        for (int v=0; v<n; ++v) if (!(weak[v]&all)) keep&=~(1u<<v);
        if (keep==all) return false;
        all=keep;
    }
    return true;
}

int main(int argc, char** argv) {
    int limit=argc==2 ? std::atoi(argv[1]) : 8;
    if (limit<1 || limit>9) return 2;
    std::vector<Graph> inputs(1);
    std::cout<<"order types with_weak_cycle\n";
    for (int n=1; n<=limit; ++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        unsigned fan=1u<<(n-1);
        for (const auto& parent:inputs) for (unsigned mask=0; mask<fan; ++mask) {
            Graph out=parent;
            out[n-1]=mask;
            for (int i=0; i<n-1; ++i) if (!(mask&(1u<<i))) out[i]|=fan;
            if (!seen.insert(canonical(out,n)).second) continue;
            if (!acyclicWeak(out,n)) {
                std::cout<<"cycle in order "<<n<<" rows";
                for (int i=0; i<n; ++i) std::cout<<' '<<out[i];
                std::cout<<std::endl;
                return 1;
            }
            next.push_back(out);
        }
        inputs=std::move(next);
        std::cout<<n<<' '<<inputs.size()<<" 0"<<std::endl;
    }
}
