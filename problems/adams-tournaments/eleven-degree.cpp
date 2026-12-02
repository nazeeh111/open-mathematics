// c++ -O3 -std=c++17 eleven-degree.cpp -o eleven-degree && ./eleven-degree
#include "tournament_canonical.hpp"
#include <iostream>
#include <set>
using Wide=std::array<unsigned,11>;

// Isomorphism representatives of eligible nine-vertex bases. Deletion of t
// vertices reduces a degree by at most t, so pruning partial graphs is safe.
std::vector<Graph> eligibleBases() {
    std::vector<Graph> parents(1);
    for(int n=1;n<=9;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        for(const auto& g:parents) for(unsigned m=0;m<(1u<<(n-1));++m) {
            auto h=g;
            h[n-1]=m;
            for(int i=0;i<n-1;++i) if(!(m>>i&1)) h[i]|=1u<<(n-1);
            bool ok=true;
            for(int i=0;i<n;++i) if(pop(h[i])>5 || pop(h[i])+9-n<3) ok=false;
            if(ok && seen.insert(canonical(h,n)).second) next.push_back(h);
        }
        parents=std::move(next);
    }
    return parents;
}

int paths(const Wide& h,int u,int v,unsigned remaining) {
    int total=(h[u]>>v)&1;
    for(unsigned bits=h[u]&remaining;bits;bits&=bits-1) {
        int i=__builtin_ctz(bits);
        total+=paths(h,i,v,remaining^(1u<<i));
    }
    return total;
}

bool improves(const Wide& h,int u,int v) {
    unsigned remaining=2047^(1u<<u)^(1u<<v);
    return paths(h,u,v,remaining)-1<paths(h,v,u,remaining);
}

int main() {
    auto bases=eligibleBases();
    std::array<unsigned long long,6> counts{},pair{},other{};
    std::cout<<"eligible_nine_vertex_types "<<bases.size()<<std::endl;
    for(const auto& g:bases) {
        unsigned low=0,mid=0,high=0;
        for(int i=0;i<9;++i) {
            if(pop(g[i])==3) low|=1u<<i;
            else if(pop(g[i])==4) mid|=1u<<i;
            else high|=1u<<i;
        }
        // x -> y. Each high vertex loses to both, each low beats both.
        for(unsigned split=mid;;split=(split-1)&mid) {
            unsigned x=high|split,y=high|(mid^split);
            int d=pop(x)+1;
            {
                int family=std::abs(d-5);
                ++counts[family];
                Wide h{};
                h[9]=x|1024; h[10]=y;
                for(int i=0;i<9;++i) h[i]=g[i]|((x>>i&1)?0:512)|((y>>i&1)?0:1024);
                if(improves(h,9,10)) ++pair[family];
                else {
                    bool found=false;
                    // First try an edge from a lower to a higher outdegree.
                    for(int pass=0;pass<2 && !found;++pass)
                        for(int i=0;i<11 && !found;++i)
                            for(unsigned arcs=h[i];arcs && !found;arcs&=arcs-1) {
                                int j=__builtin_ctz(arcs);
                                if(pass==0 && pop(h[i])>=pop(h[j])) continue;
                                found=improves(h,i,j);
                            }
                    if(!found) {
                        std::cerr<<"counterexample candidate";
                        for(auto b:h) std::cerr<<' '<<b;
                        std::cerr<<'\n'; return 1;
                    }
                    ++other[family];
                }
            }
            if(!split) break;
        }
    }
    std::cout<<"scores encodings pair_descent other_descent\n";
    for(int f=0;f<=5;++f)
        std::cout<<(5-f)<<",5^9,"<<(5+f)<<' '<<counts[f]<<' '<<pair[f]<<' '<<other[f]<<'\n';
}
