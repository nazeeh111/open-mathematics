// Exhaustive test for a long geodesic to an image omitting state zero.
// Build: c++ -std=c++17 -O3 paths.cpp -o paths
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <iostream>
#include <vector>

template<int N, int Limit>
struct Search {
    static constexpr int sets = 1 << N;
    static constexpr int maps = [] { int r = 1; for (int i=0;i<N;++i) r*=N; return r; }();
    static constexpr int blocks = (maps+63)/64;
    using Bits = std::array<uint64_t, blocks>;
    Bits exact[sets][sets]{}, contained[sets][sets]{}, misses[sets]{};
    std::vector<int> path;
    std::array<uint64_t,Limit+2> counts{};
    uint64_t candidates = 0, branches = 0, witnesses = 0;
    std::array<std::array<unsigned char,sets>,maps> action{};
    std::vector<std::array<int,sets>> symmetries;
    std::vector<int> selected;

    Search() {
        std::array<int,N> permutation;
        std::iota(permutation.begin(),permutation.end(),0);
        do {
            std::array<int,sets> perm{};
            for (int s=1;s<sets;++s)
                for (int i=0;i<N;++i) if (s>>i&1) perm[s] |= 1<<permutation[i];
            symmetries.push_back(perm);
        } while (std::next_permutation(permutation.begin()+1,permutation.end()));
        for (int id=0; id<maps; ++id) {
            int code=id;
            int letter[N];
            for (int &t:letter) { t=code%N; code/=N; }
            for (int s=1;s<sets;++s) {
                int image=0;
                for (int i=0;i<N;++i) if (s>>i&1) image |= 1<<letter[i];
                uint64_t bit=uint64_t{1}<<(id%64);
                action[id][s]=image;
                exact[s][image][id/64] |= bit;
                if (!(image&1)) misses[s][id/64] |= bit;
                for (int t=1;t<sets;++t) if (!(image & ~t)) contained[s][t][id/64] |= bit;
            }
        }
    }

    static bool overlap(const Bits &a, const Bits &b) {
        for (int i=0;i<blocks;++i) if (a[i]&b[i]) return true;
        return false;
    }

    bool canonical() const {
        for (const auto &p:symmetries) {
            for (int s:path) {
                if (p[s]<s) return false;
                if (p[s]>s) break;
            }
        }
        return true;
    }

    // Distances from the start using the selected letters plus the known
    // existence of each suffix. A reached subset of path[j] can use that suffix.
    bool shortcut() const {
        std::array<int,sets> distance, suffix;
        distance.fill(sets);
        suffix.fill(sets);
        for (int s=1;s<sets;++s) {
            if (!(s&1)) suffix[s]=0;
            for (int j=0;j<=Limit;++j)
                if (!(s & ~path[j])) suffix[s]=std::min(suffix[s],Limit+1-j);
        }
        // Also start at every path position, with its known prefix cost.
        for (int j=0;j<=Limit;++j) distance[path[j]]=j;
        for (int cost=0;cost<=Limit;++cost) {
            for (int s=1;s<sets;++s) if (distance[s]==cost) {
                if (cost+suffix[s]<=Limit) return true;
                for (int letter:selected) {
                    int t=action[letter][s];
                    distance[t]=std::min(distance[t],cost+1);
                }
            }
        }
        return false;
    }

    void realize(const Bits &allowed) {
        ++branches;
        if (shortcut()) return;
        const Bits *best=nullptr;
        int bestSize=maps+1;
        for (int i=0;i<=Limit;++i) {
            const Bits &need=i==Limit ? misses[path[i]] : exact[path[i]][path[i+1]];
            bool hit=false;
            for (int a:selected) if (need[a/64]>>(a%64)&1) hit=true;
            if (hit) continue;
            int size=0;
            for (int b=0;b<blocks;++b) size+=__builtin_popcountll(allowed[b]&need[b]);
            if (size<bestSize) { best=&need; bestSize=size; }
        }
        if (!best) { ++witnesses; return; }
        // Partition the choices by the first selected member of this requirement.
        Bits remaining=allowed;
        for (int b=0;b<blocks;++b) {
            uint64_t choices=remaining[b]&(*best)[b];
            while (choices) {
                int bit=__builtin_ctzll(choices);
                selected.push_back(64*b+bit);
                realize(remaining);
                selected.pop_back();
                remaining[b]&=~(uint64_t{1}<<bit);
                choices&=choices-1;
            }
        }
    }

    void visit(const Bits &allowed) {
        const int k=static_cast<int>(path.size());
        ++counts[k];
        if (k==Limit+1) {
            if (overlap(allowed, misses[path.back()])) { ++candidates; realize(allowed); }
            return;
        }
        // All letters must still hit zero on the current image.
        Bits safe=allowed;
        for (int b=0;b<blocks;++b) safe[b] &= ~misses[path.back()][b];
        for (int next=1; next<sets; next+=2) {
            if (__builtin_popcount(next)>__builtin_popcount(path.back())) continue;
            bool dominated=false;
            for (int s:path) if (!(s & ~next)) dominated=true;
            if (dominated || !overlap(safe,exact[path.back()][next])) continue;
            Bits viable=safe;
            // Jumping directly into a subset of next saves at least one letter.
            for (int i=0;i+1<k;++i)
                for (int b=0;b<blocks;++b) viable[b] &= ~contained[path[i]][next][b];
            bool realizable=overlap(viable,exact[path.back()][next]);
            for (int i=0;realizable && i+1<k;++i)
                realizable=overlap(viable,exact[path[i]][path[i+1]]);
            if (realizable) {
                path.push_back(next);
                if (canonical()) visit(viable);
                path.pop_back();
            }
        }
    }
    void run() {
        Bits all{};
        all.fill(~uint64_t{0});
        // Up to renaming states fixing zero, one initial mask per cardinality.
        for (int r=1;r<=N;++r) { path={(1<<r)-1}; visit(all); }
        std::cout << "n=" << N << " bound=" << Limit << " viable prefixes by size:";
        for (int k=1;k<=Limit+1;++k) std::cout << ' ' << counts[k];
        std::cout << " terminal candidates=" << candidates << " alphabet branches=" << branches << " surviving=" << witnesses << '\n';
    }
};
int main() {
    static Search<2,2> two;
    static Search<3,4> three;
    static Search<5,7> control;
    two.run();
    three.run();
    control.run();
    static Search<4,6> four;
    static Search<5,8> five;
    four.run();
    five.run();
    return (two.witnesses || three.witnesses || four.witnesses || five.witnesses || !control.witnesses) ? EXIT_FAILURE : EXIT_SUCCESS;
}
