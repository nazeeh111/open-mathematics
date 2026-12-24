// Enumerate half subsets of P^1(F_p) up to PGL and complementation.
// Output is untrusted. check_paley.py rederives coverage without this program.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using mask = std::uint32_t;

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int p=std::atoi(argv[1]);
    if (p<5 || p>29 || p%4!=1) return 2;
    for (int d=2; d*d<=p; ++d) if (p%d==0) return 2;
    const int m=(p+1)/2;
    const mask full=(mask(1)<<(p+1))-1;
    const mask flag=(mask(1)<<p)|3;
    std::array<int,32> inv{};
    for (int i=1;i<p;++i) for(int j=1;j<p;++j) if (i*j%p==1) inv[i]=j;
    using perm = std::array<mask,32>;
    std::vector<perm> action;
    // One representative of each invertible 2x2 matrix modulo scalar.
    for (int c=0;c<=1;++c) for(int d=(c?0:1);d<(c?p:2);++d)
    for (int a=0;a<p;++a) for(int b=0;b<p;++b) {
        if ((a*d-b*c)%p==0) continue;
        perm r{};
        for (int z=0;z<=p;++z) {
            int u=(z==p?a:a*z+b)%p, v=(z==p?c:c*z+d)%p;
            r[z]=mask(1)<<(v?u*inv[v]%p:p);
        }
        action.push_back(r);
    }
    if(action.size()!=std::size_t(p*p*p-p)) return 3;
    std::vector<bool> seen(std::size_t(1)<<(p-2));
    std::size_t reps=0;
    mask choose=(mask(1)<<(m-3))-1, stop=mask(1)<<(p-2);
    do {
        if (!seen[choose]) {
            mask S=(choose<<2)|flag;
            std::cout<<S<<'\n';
            ++reps;
            std::array<int,16> bits{};
            int count=0;
            for(int i=0;i<=p;++i) if (S&(mask(1)<<i)) bits[count++]=i;
            for(const auto& g:action) {
                mask U=0;
                for(int i=0;i<count;++i) U|=g[bits[i]];
                if (!(U&1)) U^=full;
                if ((U&flag)==flag) seen[(U^flag)>>2]=true;
            }
        }
        if (!choose) break;
        mask low=choose&(-choose);
        mask next=choose+low;
        choose=next|(((next^choose)>>2)/low);
    } while (choose<stop);
    std::cerr<<"prime "<<p<<", representatives "<<reps<<'\n';
    return !std::cout;
}
