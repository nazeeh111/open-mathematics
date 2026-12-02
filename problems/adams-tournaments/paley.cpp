// Build: c++ -O3 -std=c++17 paley.cpp -o paley
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Count = std::uint64_t;
using Mask = std::uint32_t;

// At q=27, numbers encode the coefficients of 1,t,t^2 in base 3,
// where t^3=t+1. The polynomial t^3-t-1 has no root in F_3.
struct Field {
    int q;
    int add(int a, int b) const {
        if (q != 27) return (a+b)%q;
        int s=0;
        for (int place=1;place<=9;place*=3) {
            s+=place*((a/place+b/place)%3);
        }
        return s;
    }
    int neg(int a) const { return q==27 ? add(a,a) : (q-a)%q; }
    int mul(int a,int b) const {
        if (q!=27) return a*b%q;
        int c[5]={};
        for(int i=0,x=a;i<3;++i,x/=3)
            for(int j=0,y=b;j<3;++j,y/=3) c[i+j]+=(x%3)*(y%3);
        for(int k=4;k>=3;--k) {
            c[k-3]+=c[k]; c[k-2]+=c[k];
        }
        return c[0]%3+3*(c[1]%3)+9*(c[2]%3);
    }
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
    std::array<std::vector<Count>,2> dp;
    std::array<std::vector<Count>,2> totals;
    for(int s=0;s<2;++s) {
        dp[s].resize(end);
        totals[s].resize(bits+1);
        dp[s][0]=totals[s][0]=square[endpoint[s]];
        trans[s].resize(bits);
        for(int j=0;j<bits;++j) {
            int z=labels[s][j];
            if(!square[f.add(endpoint[s],f.neg(z))]) continue;
            pred[s]|=1u<<j;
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
                Count value=0;
                for(Mask choices=m&pred[s];choices;choices&=choices-1) {
                    int j=__builtin_ctz(choices);
                    const auto& tr=trans[s][j];
                    // The lookup table omits j, the promoted endpoint.
                    value=checked_add(value,dp[tr.side][tr.permute(m)]);
                }
                dp[s][m]=value;
                totals[s][len]=checked_add(totals[s][len],value);
            }
            Mask low=m&-m, next=m+low;
            m=next|(((next^m)/low)>>2);
        }
    }
    Count gained=0,lost=0;
    std::cout<<"q length gained lost\n";
    for(int k=1;k<=bits;++k) {
        gained=checked_add(gained,totals[0][k]);
        lost=checked_add(lost,totals[1][k]);
        std::cout<<q<<' '<<k+2<<' '<<totals[0][k]<<' '<<totals[1][k]<<'\n';
    }
    std::cout<<"total "<<q<<' '<<gained<<' '<<lost<<std::endl;
}

int main(int argc,char**argv) {
    if(argc!=2) return 1;
    int q=std::stoi(argv[1]);
    if(q!=3 && q!=7 && q!=11 && q!=19 && q!=23 && q!=27) return 1;
    run({q});
}
