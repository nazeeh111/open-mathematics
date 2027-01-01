// Extend paley.cpp to lists of up to three disjoint nonempty paths.
// Entries at each word count the possible breaks, even at a legal step.
#ifdef NDEBUG
#error Assertions required
#endif
#include <cassert>
#include <string>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Count = std::uint64_t;
using Mask = std::uint32_t;

using Big=__uint128_t;
std::string decimal(Big x) {
    if (x<10) return std::string(1,'0'+int(x));
    return decimal(x/10)+char('0'+int(x%10));
}

struct Field {
    int q;
    int add(int a,int b) const { return (a+b)%q; }
    int neg(int a) const { return (q-a)%q; }
    int mul(int a,int b) const { return a*b%q; }
};
Count checked_add(Count a, Count b) {
    if (UINT64_MAX-a<b) throw std::overflow_error("path count");
    return a+b;
}

struct Transition {
    int side;
    std::array<std::array<Mask,256>,4> table{};
    Mask permute(Mask m) const {
        return table[0][m&255] | table[1][(m>>8)&255] |
               table[2][(m>>16)&255] | table[3][m>>24];
    }
};

void run(Field f) {
    int q=f.q, bits=q-2;
    Mask end=1u<<bits;
    std::vector<bool> square(q);
    for(int x=1;x<q;++x) square[f.mul(x,x)]=true;
    std::array<int,2> endpoint={1,f.neg(1)};
    std::array<std::vector<int>,2> labels, index;
    for(int side=0;side<2;++side) {
        index[side].assign(q,-1);
        for(int x=1;x<q;++x) if(x!=endpoint[side]) {
            index[side][x]=labels[side].size();
            labels[side].push_back(x);
        }
    }
    std::array<Mask,2> pred{};
    std::array<std::vector<Transition>,2> trans;
    using Triple=std::array<Count,3>;
    std::array<std::vector<Triple>,2> dp;
    Big totals[2][24][3]={};
    for(int s=0;s<2;++s) {
        dp[s].resize(end);
        dp[s][0][0]=square[endpoint[s]];
        dp[s][0][1]=1;
        for(int j=0;j<3;++j) totals[s][2][j]=dp[s][0][j];
        trans[s].resize(bits);
        for(int j=0;j<bits;++j) {
            int z=labels[s][j];
            if(square[f.add(endpoint[s],f.neg(z))]) pred[s]|=1u<<j;
            auto& tr=trans[s][j];
            tr.side=square[z]?0:1;
            int k=1;
            while(k<q && f.mul(k,z)!=endpoint[tr.side]) ++k;
            if(k==q || !square[k]) throw std::logic_error("multiplier");
            for(int b=0;b<bits;++b) if(b!=j) {
                int newbit=index[tr.side][f.mul(k,labels[s][b])];
                if(newbit<0) throw std::logic_error("invalid interior");
                for(int key=0;key<256;++key) if(key & (1<<(b%8)))
                    tr.table[b/8][key]|=1u<<newbit;
            }
        }
    }
    for(int len=1;len<=bits;++len) {
        for(Mask m=(1u<<len)-1;m<end;) {
            for(int s=0;s<2;++s) {
                Triple value{};
                for(Mask choices=m;choices;choices&=choices-1) {
                    int j=__builtin_ctz(choices);
                    const auto& tr=trans[s][j];
                    // The lookup table omits j, the promoted endpoint.
                    const auto& a=dp[tr.side][tr.permute(m)];
                    if(pred[s]>>j&1)
                        for(int k=0;k<3;k++) value[k]=checked_add(value[k],a[k]);
                    for(int k=1;k<3;k++) value[k]=checked_add(value[k],a[k-1]);
                }
                dp[s][m]=value;
                for(int j=0;j<3;j++) totals[s][len+2][j]+=value[j];
            }
            Mask low=m&-m, next=m+low;
            m=next|(((next^m)/low)>>2);
        }
    }
    const Big pairs=q*(q-1)/2;
    std::cout<<q<<" 1 0 "<<q<<" 0 0\n";
    for(int l=2;l<=q;++l) {
        Big c=pairs*totals[1][l][0];
        assert(c%l==0);
        std::cout<<q<<" "<<l<<" "<<decimal(c/l);
        for(int j=0;j<3;++j)
            std::cout<<" "<<decimal(pairs*(totals[0][l][j]+totals[1][l][j]));
        std::cout<<"\n";
    }
    std::cout<<std::flush;
}

int main(){
    for(int q : {7,19}) run({q});
}
