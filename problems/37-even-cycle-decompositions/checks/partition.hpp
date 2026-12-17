#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace partition_check {
using Edges=std::vector<std::pair<int,int>>;
inline void insist(bool b,const std::string& msg) {
    if(!b)throw std::runtime_error(msg);
}
struct Circuit {
    uint32_t sites=0;
    int length=0;
};
struct Partition {
    int trit[23]{};
    std::vector<Circuit> cycles;
    Partition(int n,const Edges& edges,uint64_t word) {
        insist(n>=2 && n<=23 && int(edges.size())==2*n,"order/size");
        std::vector<int> star[23];
        for(int i=0;i<2*n;++i) {
            auto [a,b]=edges[i];
            insist(0<=a && a<b && b<n,"incidences");
            star[a].push_back(i);
            star[b].push_back(i);
        }
        int turn[23][46]{};
        for(int i=0;i<n;i++) {
            insist(star[i].size()==4,"degree");
            trit[i]=word%3;word/=3;
            const auto pair=[&](int a,int b) {
                turn[i][star[i][a]]=star[i][b];
                turn[i][star[i][b]]=star[i][a];
            };
            if(!trit[i]){pair(0,1);pair(2,3);}
            if(trit[i]==1){pair(0,2);pair(1,3);}
            if(trit[i]==2){pair(0,3);pair(1,2);}
        }
        insist(word==0,"overlong word");
        bool taken[46]{};
        for(int e=2*n-1;e>=0;--e)if(!taken[e]) {
            Circuit record;
            int start=edges[e].second,v=start,k=e;
            do {
                insist(!taken[k] && !(record.sites>>v&1),"repeated vertex or edge");
                taken[k]=true;
                record.sites|=uint32_t(1)<<v;
                ++record.length;
                auto [x,y]=edges[k];
                insist(x==v || y==v,"broken transition");
                v=(x==v?y:x);
                k=turn[v][k];
            }while(k!=e);
            insist(v==start,"open orbit");
            cycles.push_back(record);
        }
    }
};
} // namespace partition_check
