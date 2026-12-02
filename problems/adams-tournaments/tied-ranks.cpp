// Modular coefficient tables for the tied-rank path count; driven by tied-ranks.py.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using Word=std::uint32_t;
using Wide=std::uint64_t;

struct Modulus {
    Word prime;
    Wide gap; // prime = 2^32-gap, gap < 1024
    Word reduce(Wide x) const {
        x=static_cast<Word>(x)+(x>>32)*gap;
        x=static_cast<Word>(x)+(x>>32)*gap;
        x=static_cast<Word>(x)+(x>>32)*gap;
        return static_cast<Word>(x>=prime ? x-prime : x);
    }
};

int main() {
    int q,m; Word mask,p;
    if(!(std::cin>>q>>m>>mask>>p)) return 2;
    Modulus mod{p,(Wide{1}<<32)-p};
    if(q<3 || q>15 || !(q%2) || m<1 || m>60 || mod.gap>=1024) return 2;
    int radix=m+1;
    std::vector<std::size_t> place(q);
    std::size_t states=1;
    for(int i=0;i<q;++i){place[i]=states;states*=radix;if(states>5000000)return 2;}
    std::vector<Word> full(radix),inverse(radix);
    for(int i=0;i<=m;++i){
        std::cin>>full[i]>>inverse[i];
        if(mod.reduce(Wide(full[i])*inverse[i])!=1) return 2;
    }
    std::vector<std::vector<int>> pred(q);
    for(int v=0;v<q;++v)for(int d=1;d<q;++d) if((mask>>d)&1)
        pred[v].push_back((v+q-d)%q);
    std::vector<Word> dp(states*q), weight(states);
    weight[0]=1;
    std::vector<Word> terms(q*radix*radix);
    std::vector<int> count(q);
    for(std::size_t code=1;code<states;++code){
        // Maintain the base-radix digits of code, least significant digit first.
        int digit=0;
        while(count[digit]==m){count[digit]=0;++digit;}
        ++count[digit];
        // weight[code] omits the starting block 0.
        if(count[0]) weight[code]=weight[code-count[0]];
        else {
            int j=1;
            while(!count[j])++j;
            weight[code]=mod.reduce(Wide(full[count[j]])*weight[code-place[j]*count[j]]);
        }
        if(!count[0])continue;
        for(int v=0;v<q;++v)if(count[v]){
            std::size_t prev=(code-place[v])*q;
            Wide ways=(code==1 && v==0);
            for(int w:pred[v]) ways+=dp[prev+w];
            Word value=mod.reduce(ways);
            dp[code*q+v]=value;
            if(!v || !value)continue;
            // Also omit the terminal block. Its pinned weight is applied in Python.
            Word partial=mod.reduce(Wide(value)*weight[code]);
            auto &entry=terms[(v*radix+count[0])*radix+count[v]];
            entry=mod.reduce(Wide(entry)+Wide(partial)*inverse[count[v]]);
        }
    }
    for(Word x:terms)std::cout<<x<<' ';
    std::cout<<'\n';
}
