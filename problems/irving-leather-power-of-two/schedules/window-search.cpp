#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Row = std::array<int,8>;
#include "window-blocking.hpp"
using Counts = std::array<int,256>;
struct Move { int dest, support; std::uint64_t edges; };

Counts append(const Counts &before, int support) {
    Counts after;
    for (int s=0; s<256; ++s)
        after[s] = before[s & ~support] + ((s & support)==support ? before[s] : 0);
    return after;
}

std::vector<int> rounds(int start,int end) {
    std::vector<int> events;
    for (int t=start; t<end; ++t) {
        const int d=t^(t+1);
        for (int i=0;i<8;++i)
            if (i<(i^d)) events.push_back((1<<i)|(1<<(i^d)));
    }
    return events;
}

std::uint64_t edge(int m,int w) { return std::uint64_t{1} << (8*m+w); }

struct Search {
    int lo, hi, goal=-1, start=-1;
    std::vector<Row> profiles;
    std::vector<std::vector<Move>> moves;
    std::vector<int> supports, path, bestPath;
    Counts finish{};
    std::uint64_t leaves=0, bestTies=0;
    int best=0;

    Search(int low,int high) : lo(low), hi(high) {
        Row p; std::iota(p.begin(),p.end(),0);
        do {
            bool allowed=true, initial=true, final=true;
            for (int m=0;m<8;++m) {
                const int r=m^p[m];
                allowed &= lo<=r && r<=hi;
                initial &= r==lo; final &= r==hi;
            }
            if (!allowed) continue;
            if (initial) start=profiles.size();
            if (final) goal=profiles.size();
            profiles.push_back(p);
        } while (std::next_permutation(p.begin(),p.end()));
        assert(start>=0 && goal>=0);
        moves.resize(profiles.size());
        for (int u=0;u<(int)profiles.size();++u) {
            const Row &a=profiles[u];
            Row inverse;
            for (int m=0;m<8;++m) inverse[a[m]]=m;
            for (int v=0;v<(int)profiles.size();++v) {
                const Row &b=profiles[v];
                if (u==v) continue;
                int mask=0; std::uint64_t edges=0;
                bool locked=false;
                for (int m=0;m<8;++m) if (a[m]!=b[m]) {
                    mask |= 1<<m;
                    edges |= edge(m,b[m]);
                    locked |= (a[m]^m)==hi;
                }
                if (locked) continue;
                int m=__builtin_ctz(mask), seen=0;
                while (!(seen & (1<<m))) {
                    seen |= 1<<m;
                    m = inverse[b[m]];
                }
                if (seen==mask) moves[u].push_back({v,mask,edges});
            }
        }

        // Transpose each suffix update so each terminal score is a dot product.
        finish[255]=1;
        auto suffix=rounds(hi,7);
        for (auto it=suffix.rbegin();it!=suffix.rend();++it) {
            Counts old{};
            for (int s=0;s<256;++s) {
                old[s & ~*it]+=finish[s];
                if ((s & *it)==*it) old[s]+=finish[s];
            }
            finish=old;
        }
    }

    void checkBlocking(int expected) const {
        BlockingCheck check;
        auto visitRound = [&](int t) {
            Row p;
            for (int m=0;m<8;++m) p[m]=m^t;
            check.visit(p);
        };
        for (int t=0;t<lo;++t) visitRound(t);
        for (int u : path) check.visit(profiles[u]);
        for (int t=hi+1;t<8;++t) visitRound(t);
        check.complete();
        Row options; options.fill(255);
        if (check.extend(0,options)!=expected) {
            std::cerr<<"blocking pair count disagrees with ideal count\n";
            std::abort();
        }
    }

    void run(int u,std::uint64_t used,const Counts &counts) {
        if (u==goal) {
            ++leaves;
            int value=std::inner_product(finish.begin(),finish.end(),counts.begin(),0);
            checkBlocking(value);
            if (value>best) { best=value; bestPath=path; bestTies=0; }
            bestTies+=(value==best);
            return;
        }
        for (const Move &move : moves[u]) {
            if (used & move.edges) continue;
            // Keep the lexicographically least support word of each commutation class.
            bool least=true;
            for (auto it=supports.rbegin();it!=supports.rend();++it) {
                if (*it & move.support) break;
                if (*it>move.support) { least=false; break; }
            }
            if (!least) continue;
            supports.push_back(move.support); path.push_back(move.dest);
            run(move.dest,used|move.edges,append(counts,move.support));
            path.pop_back(); supports.pop_back();
        }
    }

    void report() {
        Counts initial; initial.fill(1);
        for (int mask : rounds(0,lo)) initial=append(initial,mask);
        std::uint64_t used=0;
        for (int m=0;m<8;++m) used |= edge(m,profiles[start][m]);
        path.push_back(start);
        run(start,used,initial);
        std::cout<<"window "<<lo<<" "<<hi<<" traces "<<leaves<<" max "<<best
                 <<" maximizers "<<bestTies<<" trajectory";
        for (int u : bestPath) {
            std::cout<<" ";
            for (int w : profiles[u]) std::cout<<w;
        }
        std::cout<<std::endl;
    }
};

int main(int argc,char **argv) {
    if (argc==3) { Search(std::atoi(argv[1]),std::atoi(argv[2])).report(); return 0; }
    for (int width : {2,3})
        for (int lo=0;lo+width<=7;++lo) Search(lo,lo+width).report();
}
