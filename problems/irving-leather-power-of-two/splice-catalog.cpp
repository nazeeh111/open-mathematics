// Find componentwise maximal cardinality-sorted boundary vectors of eight-person blocks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using Function = std::array<int,256>;
using RankTable = std::array<std::array<int,8>,8>;

Function boundary(const std::vector<int> &supports) {
    Function current;
    current.fill(1);
    for(auto it=supports.rbegin();it!=supports.rend();++it) {
        // Old entries outside the support are unaffected by this pass.
        int support=*it;
        Function next;
        for(int s=0;s<256;++s)
            next[s]=current[s&~support]+((s&support)==support ? current[s] : 0);
        current=next;
    }
    return current;
}

std::vector<int> history(const std::string &table) {
    assert(table.size()==64);
    RankTable rounds{}, inverse{};
    for(int i=0;i<8;++i) for(int w=0;w<8;++w) {
        int t=table[8*i+w]-'0';
        assert(0<=t && t<8);
        rounds[t][i]=w;
        inverse[t][w]=i;
    }
    std::vector<int> supports;
    for(int t=1;t<8;++t) {
        unsigned left=255;
        while(left) {
            int i=__builtin_ctz(left);
            int cycle=0;
            while(left & (1u<<i)) {
                left^=1u<<i;
                cycle|=1u<<i;
                i=inverse[t-1][rounds[t][i]];
            }
            assert(__builtin_popcount(cycle)>=2);
            supports.push_back(cycle);
        }
    }
    return supports;
}

using Layers = std::array<std::vector<int>,9>;
Layers sortedLayers(const Function &f) {
    Layers result;
    for(unsigned s=0;s<256;++s) result[__builtin_popcount(s)].push_back(f[s]);
    for(auto &layer:result) std::sort(layer.rbegin(),layer.rend());
    return result;
}
bool dominates(const Layers &a,const Layers &b) {
    for(int k=8;k>=0;--k)
        for(size_t j=0;j<a[k].size();++j) if(a[k][j]<b[k][j]) return false;
    return true;
}

int main() {
    std::string table;
    std::set<Layers> catalog;
    int entries=0;
    while(std::cin>>table) {
        std::vector<int> moves;
        if(table=="history") {
            int length;
            std::cin>>length;
            moves.resize(length);
            for(int &s:moves) { std::cin>>s; assert(s>0 && s<256); }
        } else moves=history(table);
        ++entries;
        catalog.insert(sortedLayers(boundary(moves)));
        std::reverse(moves.begin(),moves.end());
        catalog.insert(sortedLayers(boundary(moves)));
    }
    assert(entries && !catalog.empty());
    std::vector<Layers> frontier;
    for(const auto &item:catalog) {
        if(std::any_of(frontier.begin(),frontier.end(),[&](const auto &p){return dominates(p,item);})) continue;
        frontier.erase(std::remove_if(frontier.begin(),frontier.end(),
                       [&](const auto &p){return dominates(item,p);}),frontier.end());
        frontier.push_back(item);
    }
    std::int64_t best=0;
    for(const auto &a:frontier) for(const auto &b:frontier) {
        std::int64_t sum=0;
        for(int k=0;k<=8;++k) for(size_t j=0;j<a[k].size();++j) {
            std::int64_t ab=std::int64_t(a[k][j])*b[8-k][j];
            sum+=ab*ab;
        }
        best=std::max(best,sum);
    }
    std::cout<<"records "<<entries<<" layer vectors "<<catalog.size()<<" undominated "<<frontier.size()
             <<" size-16 upper "<<best<<'\n';
}
