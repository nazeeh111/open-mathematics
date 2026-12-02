// Frontier search following the subhistory whose events omit a marked unit
// in their causal support. All remaining events use every unit transitively.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

class SuffixBound {
    using Bits = std::uint64_t;
    using Weights = std::array<unsigned char,64>;
    using Causes = std::array<unsigned char,6>;
    struct Action { Bits edges; int moved; bool cycle; std::array<int,6> p; };
    std::vector<Action> actions;
    std::unordered_map<std::string,int> cache;
    int units;
    int score_floor, used_limit, outside_factors;
    std::unordered_map<Bits,bool> factor_cache;

    static Bits step(Bits seen,const Action &a) {
        Bits next=0;
        for(int i=0;i<6;++i) for(int j=0;j<6;++j)
            if(i==j || (seen & (Bits{1} << (6*i+a.p[j])))) next |= Bits{1} << (6*i+j);
        return next;
    }

public:
    explicit SuffixBound(int unit_count, int floor=38,int max_used=36, int factors=0): units((1<<unit_count)-1), score_floor(floor), used_limit(max_used), outside_factors(factors) {
        std::array<int,6> p{0,1,2,3,4,5};
        do {
            Bits edges=0; int moved=0;
            for(int i=0;i<6;++i) if(p[i]!=i) {
                edges |= Bits{1} << (6*i+p[i]); moved |= 1<<i;
            }
            int orbit=0;
            if(moved) {
                int i=__builtin_ctz(moved);
                while(!(orbit & (1<<i))) {orbit|=1<<i;i=p[i];}
            }
            actions.push_back({edges,moved,moved!=0 && orbit==moved,p});
        }while(std::next_permutation(p.begin(),p.end()));
    }

    // An inherited factor leaves four edges inside a six-person triple.
    // The min-cut of the bipartite graph with row/column capacity f must
    // therefore admit 4f distinct unused edges. Column relabeling is harmless.
    bool factor_room(Bits used) {
        if (!outside_factors) return true;
        const int edges = 36 - __builtin_popcountll(used);
        if (edges < 4 * outside_factors) return false;
        // At most four unvisited edges per vertex remain after the central cut.
        // Four matchings cover them, so the largest f cover at least ceil(fE/4).
        if (outside_factors >= 4 || outside_factors * edges > 4 * (4 * outside_factors - 1))
            return true;
        auto old = factor_cache.find(used);
        if (old != factor_cache.end()) return old->second;
        for (int subset = 1; subset < 64; ++subset) {
            int need = outside_factors * (__builtin_popcount(static_cast<unsigned>(subset)) - 2);
            if (need <= 0) continue;
            int capacity = 0;
            for (int j = 0; j < 6; ++j) {
                int available = 0;
                for (int i = 0; i < 6; ++i)
                    if ((subset & (1 << i)) && !(used & (Bits{1} << (6*i+j)))) ++available;
                capacity += std::min(outside_factors, available);
                if (capacity >= need) break;
            }
            if (capacity < need) return factor_cache[used] = false;
        }
        return factor_cache[used] = true;
    }

    int compute(Bits used,const Weights &w,const Causes &causal) {
        std::array<int,64> union_cause{};
        std::array<bool,64> first{};
        std::vector<const Action*> choices;
        for(int m=1;m<64;++m) union_cause[m]=union_cause[m & (m-1)] | causal[__builtin_ctz(m)];
        std::array<int,64> possible{};
        for(const auto &p:actions) if(!(p.edges & used)) {
            ++possible[p.moved];
            if(p.cycle && __builtin_popcountll(used | p.edges)<=used_limit && union_cause[p.moved]==units && factor_room(used | p.edges)) {
                first[p.moved]=true;
                choices.push_back(&p);
            }
        }
        int best=std::max(score_floor,std::accumulate(w.begin(),w.end(),0));
        if(choices.empty()) return best;
        for(int i=0;i<6;++i) for(int m=0;m<64;++m)
            if(m & (1<<i)) first[m] |= first[m^(1<<i)];
        for(int m=1;m<64;++m) if(!first[m]) possible[m]=0;
        for(int i=0;i<6;++i) for(int m=0;m<64;++m)
            if(m & (1<<i)) possible[m] += possible[m^(1<<i)];
        constexpr int maxs[7]{1,1,2,3,10,16,48};
        int cap=0;
        for(int m=0;m<64;++m)
            cap+=w[m]*std::min(possible[m],maxs[__builtin_popcount(static_cast<unsigned>(m))]);
        cap=std::min(cap,48);
        if(cap<=best) return best;
        std::string key(reinterpret_cast<const char*>(&used),sizeof(used));
        key.append(reinterpret_cast<const char*>(w.data()),w.size());
        key.append(reinterpret_cast<const char*>(causal.data()),causal.size());
        const auto old=cache.find(key);
        if(old!=cache.end()) return old->second;
        for(const auto *p:choices) {
            Weights next{};
            for(int m=0;m<64;++m) {
                next[m & ~p->moved] += w[m];
                if((m & p->moved)==p->moved) next[m]+=w[m];
            }
            Causes nc=causal;
            for(int i=0;i<6;++i) if(p->moved & (1<<i)) nc[i]=units;
            best=std::max(best,compute(step(used,*p),next,nc));
            if(best>=cap) break;
        }
        cache.emplace(std::move(key),best);
        return best;
    }
};
