// A degree-free upper bound with one complete side fixed, using partial assignments.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>

using Row = std::array<int,8>;
using Mask = unsigned;
class Counter {
    std::array<Row,8> rank;
    std::unordered_map<std::uint32_t,int> cache;
public:
    explicit Counter(const std::array<Row,8>& r):rank(r) {}
    int upper(const Row &p, Mask men) {
        if (!(men & (men-1))) return 1;
        std::uint32_t key=0;
        for(int i=0;i<8;++i) if(men & (1u<<i)) key |= std::uint32_t(p[i]+1) << (4*i);
        auto known=cache.find(key);
        if(known!=cache.end()) return known->second;
        std::array<Mask,8> edges{};
        for(int i=0;i<8;++i) for(int j=0;j<8;++j)
            if((men & (1u<<j)) && rank[i][p[i]]<rank[i][p[j]]) edges[i]|=1u<<j;
        Row cycle{};
        int best=1;
        auto explore=[&](auto &&self,int depth,Mask moved)->void {
            int first=cycle[0], last=cycle[depth-1];
            if(edges[last] & (1u<<first)) {
                Row next=p;
                for(int k=0;k<depth;++k) next[cycle[k]]=p[cycle[(k+1)%depth]];
                best=std::max(best,upper(next,men)+upper(p,men^moved));
            }
            Mask available=edges[last] & ~moved & (255u << first);
            while(available) {
                int j=__builtin_ctz(available);
                available &= available-1;
                cycle[depth]=j;
                self(self,depth+1,moved | (1u<<j));
            }
        };
        for(int i=0;i<8;++i) if(men & (1u<<i)) {
            cycle[0]=i;
            explore(explore,1,1u<<i);
        }
        cache.emplace(key,best);
        return best;
    }
    size_t states() const { return cache.size(); }
};

int main() {
    Row start;
    std::iota(start.begin(),start.end(),0);
    std::array<Row,8> ranks;
    for(int i=0;i<8;++i) for(int w=0;w<8;++w) ranks[i][w]=i^w;
    Counter fixed(ranks);
    int upper=fixed.upper(start,255);
    std::cout<<"upper "<<upper<<" states "<<fixed.states()<<'\n';
}
