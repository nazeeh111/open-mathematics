// Exhaust every isomorphism class at the requested order (at most nine).
#include "tournament_canonical.hpp"
#include <iostream>
#include <set>
#include <cstdlib>

struct Result { int descending=0, cycles=0, allTails=0, both=0; };

Result measure(const Graph& g,int n) {
    int paths[10][9][9]{};
    unsigned full=(1u<<n)-1;
    for(int s=0;s<n;++s) {
        auto walk=[&](auto&& self,int last,unsigned left)->void {
            ++paths[n-pop(left)][s][last];
            for(unsigned b=g[last]&left;b;b&=b-1) {
                int v=__builtin_ctz(b);
                self(self,v,left^(1u<<v));
            }
        };
        walk(walk,s,full^(1u<<s));
    }
    Result r;
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(g[i]>>j&1) {
        int change=paths[n][i][j]-paths[n][j][i];
        r.descending+=(change<0);
        r.cycles+=paths[n][j][i];
        int tail=0;
        bool all=true;
        for(int length=n;length>=3;--length) {
            tail+=paths[length][i][j]-paths[length][j][i];
            all=all && tail<0;
        }
        r.allTails+=all;
        r.both+=(change<0 && tail<0);
    }
    r.cycles/=n;
    return r;
}

int main(int argc,char** argv) {
    int limit=argc==2?std::atoi(argv[1]):8;
    if(limit<3||limit>9) return 1;
    std::vector<Graph> graphs(1);
    for(int n=2;n<=limit;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        int strong=0,bad=0,fewest=n*n,noTails=0,noBoth=0;
        for(auto g:graphs) for(unsigned mask=0;mask<(1u<<(n-1));++mask) {
            Graph h=g;
            h[n-1]=mask;
            for(int i=0;i<n-1;++i) if(!(mask>>i&1)) h[i]|=1u<<(n-1);
            if(!seen.insert(canonical(h,n)).second) continue;
            next.push_back(h);
            if(n<3) continue;
            auto r=measure(h,n);
            if(!r.cycles) continue;
            ++strong;
            if(!r.allTails && ++noTails==1) {
                std::cout<<"no common tail "<<n<<" rows";
                for(int i=0;i<n;++i) std::cout<<" "<<h[i];
                std::cout<<std::endl;
            }
            if(!r.both && ++noBoth==1) {
                std::cout<<"no common Hamilton and total "<<n<<" rows";
                for(int i=0;i<n;++i) std::cout<<" "<<h[i];
                std::cout<<std::endl;
            }
            fewest=std::min(fewest,r.descending);
            if(!r.descending && ++bad==1) {
                std::cout<<"witness "<<n<<" cycles "<<r.cycles<<" rows";
                for(int i=0;i<n;++i) std::cout<<" "<<h[i];
                std::cout<<std::endl;
            }
        }
        graphs.swap(next);
        if(n>=3) std::cout<<n<<" classes "<<graphs.size()<<" Hamiltonian "<<strong
                         <<" no-descent "<<bad<<" minimum-descending "<<fewest<<" no-common-tail "<<noTails<<" no-common-both "<<noBoth<<std::endl;
    }
}
