#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <vector>

using Graph = std::array<unsigned, 9>;
inline int pop(unsigned x) { return __builtin_popcount(x); }

inline std::uint64_t rootedKey(const Graph& out, int n, int root) {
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

inline std::uint64_t canonical(const Graph& out, int n) {
    // The minimum-outdegree root is chosen up to ties.
    int minimum=n;
    for (int v=0; v<n; ++v) minimum=std::min(minimum,pop(out[v]));
    std::uint64_t best=UINT64_MAX;
    for (int v=0; v<n; ++v) if (pop(out[v])==minimum)
        best=std::min(best,rootedKey(out,n,v));
    return best;
}
