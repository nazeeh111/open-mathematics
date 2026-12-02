// Verify the weighted comparison for a four-edge cut with a trivalent center.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

using Graph = std::array<unsigned,8>;
struct Type { unsigned incoming, outgoing; };
using Pattern = std::array<Type,3>;

// Terminals are a0,a1,a2,x,y. Token-to-token arcs are absent.
Graph compressed(const Pattern& runs, int k) {
    Graph g{2,12,9,17,7};
    for (int j=0; j<k; ++j) {
        g[5+j]=runs[j].outgoing;
        for (int a=0; a<5; ++a)
            if (runs[j].incoming&(1u<<a)) g[a]|=1u<<(5+j);
    }
    return g;
}

int cycles(const Graph& g,int k) {
    int result=0;
    const unsigned tokens=((1u<<k)-1)<<5;
    auto visit=[&](auto&& self,int root,int v,unsigned free)->void {
        if ((g[v]&(1u<<root)) && !(free&tokens)) ++result;
        for (unsigned next=free&g[v];next;next&=next-1) {
            int w=__builtin_ctz(next);
            self(self,root,w,free^(1u<<w));
        }
    };
    if (k) {
        // The first distinguished run uniquely roots any cycle using all runs.
        visit(visit,5,5,((1u<<(5+k))-1)^(1u<<5));
    } else {
        // In the core alone root each cycle at its least terminal.
        for (int a=0;a<5;++a) visit(visit,a,a,31u&~((2u<<a)-1));
    }
    return result;
}

int weightedChange(Graph g,int k) {
    int base=cycles(g,k);
    g[4]^=1u<<2; g[2]^=1u<<4;
    int first=cycles(g,k)-base;
    g[4]^=1u<<2; g[2]^=1u<<4;
    g[3]^=1u<<0; g[0]^=1u<<3;
    return first+2*(cycles(g,k)-base);
}

int main() {
    std::vector<Type> types;
    for(unsigned i=1;i<=7;++i)for(unsigned o=0;o<=7;++o)types.push_back({i,o|24});
    for(unsigned i=0;i<=3;++i)for(unsigned o=1;o<=3;++o)types.push_back({7|(i<<3),o<<3});
    for(unsigned i=1;i<=7;++i)for(unsigned o=1;o<=3;++o)types.push_back({i,o<<3});
    std::cout<<"runs patterns minimum maximum\n";
    for(int k=0;k<=3;++k) {
        Pattern pattern{};
        int total=0,low=std::numeric_limits<int>::max(),high=std::numeric_limits<int>::min();
        auto enumerate=[&](auto&& self,int j,unsigned first)->void {
            if (j==k) {
                int v=weightedChange(compressed(pattern,k),k);
                low=std::min(low,v); high=std::max(high,v); ++total;
            } else {
                for(unsigned t=first;t<types.size();++t) {
                    pattern[j]=types[t]; self(self,j+1,t);
                }
            }
        };
        enumerate(enumerate,0,0);
        std::cout<<k<<' '<<total<<' '<<low<<' '<<high<<std::endl;
        if ((!k && high!=2) || (k && high>0)) return EXIT_FAILURE;
    }
    std::cout<<"A-singleton incoming-mask weighted-change\n";
    for(unsigned m=0;m<=7;++m) {
        Pattern singleton{};
        singleton[0]={m,31^m};
        auto single=compressed(singleton,1);
        int v=weightedChange(single,1);
        std::cout<<m<<' '<<v<<'\n';
        if(m && (v>-2 || (v==-2 && m!=4)))return EXIT_FAILURE;
        if(m==4) {
            int before=cycles(single,1);
            single[4]^=1u<<2;single[2]^=1u<<4;
            int singleChange=cycles(single,1)-before;
            // The core itself contributes zero to this one reversal.
            Graph core=compressed(singleton,0);
            int coreBefore=cycles(core,0);
            core[4]^=1u<<2;core[2]^=1u<<4;
            if(singleChange+cycles(core,0)-coreBefore!=-4)return EXIT_FAILURE;
        }
    }
    std::cout<<"B-singleton incoming-mask weighted-change\n";
    for(unsigned m=7;m<=31;m+=8) {
        Pattern singleton{};
        singleton[0]={m,31^m};
        int v=weightedChange(compressed(singleton,1),1);
        std::cout<<m<<' '<<v<<'\n';
        if(m!=31 && v>=-2) return EXIT_FAILURE;
    }
}
