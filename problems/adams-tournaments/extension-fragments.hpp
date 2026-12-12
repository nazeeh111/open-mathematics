#pragma once
#include "tournament_canonical.hpp"
#include <set>

using Rows=std::array<unsigned,11>;
using Paths=std::array<std::array<int,11>,11>;

std::vector<Graph> allBases(int size,bool central) {
    std::vector<Graph> parents(1);
    for(int n=1;n<=size;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        for(const auto& parent:parents) for(unsigned mask=0;mask<(1u<<(n-1));++mask) {
            auto g=parent;
            g[n-1]=mask;
            for(int i=0;i<n-1;++i) if(!(mask>>i&1)) g[i]|=1u<<(n-1);
            bool eligible=true;
            if(central) for(int v=0;v<n;++v)
                if(pop(g[v])>6 || pop(g[v])+size-n<2) eligible=false;
            if(eligible && seen.insert(canonical(g,n)).second) next.push_back(g);
        }
        parents=std::move(next);
    }
    return parents;
}

Paths pathMatrix(const Rows& h,int n) {
    Paths paths{};
    auto visit=[&](auto&& self,int start,int last,unsigned free)->void {
        for(unsigned bits=h[last]&free;bits;bits&=bits-1) {
            int v=__builtin_ctz(bits);
            ++paths[start][v];
            self(self,start,v,free^(1u<<v));
        }
    };
    for(int i=0;i<n;++i) visit(visit,i,i,((1u<<n)-1)^(1u<<i));
    return paths;
}

// For the N-2 vertex base, tabulate the two path fragments on
// opposite sides of the middle vertex. A fragment can be a singleton.
struct Fragments {
    using Range=std::array<int,9>;
    using Small=std::array<Range,9>;
    std::array<std::array<Small,9>,9> pairs{};
    Small base{};
    int m;

    Fragments(const Graph& g,int n):m(n) {
        unsigned all=(1u<<m)-1;
        std::array<Small,512> suffix{};
        for(unsigned set=1;set<=all;++set) for(unsigned vs=set;vs;vs&=vs-1) {
            int v=__builtin_ctz(vs);
            auto& ends=suffix[set][v];
            ends[v]=1;
            for(unsigned bs=g[v]&set;bs;bs&=bs-1) {
                const auto& tail=suffix[set^(1u<<v)][__builtin_ctz(bs)];
                for(int j=0;j<9;++j) ends[j]+=tail[j];
            }
        }
        base=suffix[all];
        auto visit=[&](auto&& self,int start,int last,unsigned free)->void {
            for(unsigned bs=free;bs;bs&=bs-1) {
                int j=__builtin_ctz(bs);
                auto& target=pairs[last][j][start];
                const auto& tail=suffix[free][j];
                for(int v=0;v<9;++v) target[v]+=tail[v];
            }
            if(pop(free)>1) for(unsigned bs=g[last]&free;bs;bs&=bs-1) {
                int j=__builtin_ctz(bs);
                self(self,start,j,free^(1u<<j));
            }
        };
        for(int v=0;v<m;++v) visit(visit,v,v,all^(1u<<v));
    }

    Paths add(unsigned y) const {
        unsigned other=((1u<<m)-1)^y;
        Small augmented=base;
        Paths p{};
        for(unsigned bs=other;bs;bs&=bs-1) {
            int i=__builtin_ctz(bs);
            for(int u=0;u<m;++u) p[u][m]+=base[u][i];
            for(unsigned js=y;js;js&=js-1) {
                const Small& both=pairs[i][__builtin_ctz(js)];
                for(int u=0;u<9;++u) for(int v=0;v<9;++v)
                    augmented[u][v]+=both[u][v];
            }
        }
        for(unsigned js=y;js;js&=js-1) {
            int j=__builtin_ctz(js);
            for(int v=0;v<m;++v) p[m][v]+=base[j][v];
        }
        for(int u=0;u<m;++u) for(int v=0;v<m;++v)
            if(u!=v) p[u][v]=augmented[u][v];
        return p;
    }
};
