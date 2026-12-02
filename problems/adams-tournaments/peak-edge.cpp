// Direct enumeration of cycles and their incident arcs in the order-17 fixture.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

constexpr int n = 17;
using Rows = std::array<unsigned,n>;
struct Census {
    std::int64_t cycles = 0;
    std::array<std::array<std::int64_t,n>,n> incidence{};
};

Census count(const Rows& rows) {
    Census result;
    std::array<int,n> word{};
    auto grow = [&](auto&& self, int size, unsigned free) -> void {
        int last=word[size-1], root=word[0];
        if (rows[last] & (1u<<root)) {
            ++result.cycles;
            ++result.incidence[last][root];
            for (int i=1;i<size;++i) ++result.incidence[word[i-1]][word[i]];
        }
        for (unsigned options=rows[last]&free;options;options&=options-1) {
            int next=__builtin_ctz(options);
            word[size]=next;
            self(self,size+1,free^(1u<<next));
        }
    };
    for (int root=0;root<n;++root) {
        word[0]=root;
        grow(grow,1,((1u<<n)-1)&~((2u<<root)-1));
    }
    return result;
}

int main() {
    // 0=u, 1=v, 2=y, 3..9=A, 10..16=B.
    Rows rows{};
    for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) {
        bool forward;
        if (i<=1) forward=j<10;
        else if (i==2) forward=j>=10;
        else if ((i<10)==(j<10)) {
            int step=j-i;
            forward=step==1 || step==2 || step==4;
        } else forward=false;
        if (forward) rows[i]|=1u<<j;
        else rows[j]|=1u<<i;
    }
    auto before=count(rows);
    std::int64_t other=0;
    for(int u=0;u<n;++u) for(int v=0;v<n;++v)
        if(u!=0 || v!=1) other=std::max(other,before.incidence[u][v]);
    rows[0]^=2; rows[1]^=1;
    auto after=count(rows).cycles;
    std::cout<<"cycles "<<before.cycles<<" peak "<<before.incidence[0][1]
             <<" runner_up "<<other<<" after "<<after<<'\n';
    return !(before.incidence[0][1]>other && after==before.cycles);
}
