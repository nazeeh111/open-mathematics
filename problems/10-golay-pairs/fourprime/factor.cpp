// Second traversal of the exceptional branch at 4p by exact factors,
// using a different index and the product identity on 2p coordinates.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

namespace {
using Limb = uint64_t;
using Bits = __uint128_t;
constexpr Bits monomial(int i) { return Bits(1)<<i; }
constexpr Bits ones(int i) { return monomial(i)-1; }
std::string show(Bits x) {
    std::string out;
    do { out+="0123456789abcdef"[x%16]; x/=16; } while(x!=0);
    return std::string(out.rbegin(),out.rend());
}
Bits times(Limb x, Bits y) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return Bits(vmull_p64(x,y)) ^ (Bits(vmull_p64(x,y>>64))<<64);
#else
    Bits z=0;
    while (x) { z^=y<<__builtin_ctzll(x); x&=x-1; }
    return z;
#endif
}
int first(Bits x) {
    return Limb(x) ? __builtin_ctzll(Limb(x)) : 64 + __builtin_ctzll(Limb(x>>64));
}
struct Search {
    int p,m,d;
    Bits cut,base,den=0;
    Limb q,pattern[4][256]{};
    Bits k[91]{}, t[91];
    Limb freq[91]{},solvable=0,emitted=0;
    explicit Search(int prime) : p(prime),m(p/2),d(3*p-2),cut(ones(2*p)),
        base(ones(p)),q(3 | (Limb(3)<<p)) {
        // P=(1+x^p) sum_{i=0}^{p-1} x^{2i}. Retain only bits below 2p.
        for (int i=0;i<p;i++) {
            den ^= monomial(2*i);
            if (2*i<p) den ^= monomial(2*i+p);
        }
        for (int j=0;j<4;j++) for (int b=1;b<256;b++) {
            for (int r=0;r<8;r++) if (b&(1<<r)) {
                int a=8*j+r+1;
                if(a<=m) pattern[j][b] ^= Limb(monomial(a)|monomial(p+1-a));
            }
        }
        k[0]=den&ones(3*m+1);
        for (int i=1;i<=3*m;i++) {
            k[i]=monomial(i);
            if (d-i<2*p) k[i]|=monomial(d-i);
        }
        for (int i=0;i<=3*m;i++) t[i]=times(q,k[i])&cut;
    }
    void run(Limb index) {
        Limb h=Limb(base);
        for (int j=0;j<4;j++) h^=pattern[j][(index>>(8*j))&255];
        Bits s=times(h,den)&cut;
        // Each variable contributes h*k_j + (S intersect Q*k_j).
        Bits pivots[122]{},preimages[122],kernel[90];
        int dim=0;
        for (int i=3*m; i>=0; --i) {
            Bits v=(times(h,k[i])&cut)^(s&t[i]), word=t[i];
            while (v) {
                int j=first(v);
                if (!pivots[j]) {
                    pivots[j]=v;
                    preimages[j]=word;
                    break;
                }
                v^=pivots[j];
                word^=preimages[j];
            }
            if (i>0) {
                if (!v) kernel[dim++]=word;
                continue;
            }
            ++freq[dim];
            if (v) break;
            ++solvable;
            if (dim>24) throw std::runtime_error("large kernel");
            for (Limb z=0;z<(Limb(1)<<dim);z++) {
                if (z) word^=kernel[__builtin_ctzll(z)];
                std::cout<<"pair "<<index<<" "<<show(word^cut)<<'\n';
                ++emitted;
            }
        }
    }
};
}

int main(int argc, char** argv) {
    if (argc!=4) throw std::runtime_error("p begin end");
    int p=std::stoi(argv[1]);
    Limb first_id=std::stoull(argv[2]),stop=std::stoull(argv[3]);
    if (p<5 || p>61 || p%4!=1 || !first_id || first_id>=stop ||
        stop>monomial(p/2)) throw std::runtime_error("range");
    Search search(p);
    for (Limb i=first_id;i<stop;i++) search.run(i);
    std::cout<<"counts "<<p<<' '<<first_id<<' '<<stop<<' '
             <<search.solvable<<' '<<search.emitted;
    for (int i=0;i<=3*(p/2);i++) std::cout<<' '<<search.freq[i];
    std::cout<<'\n';
    if (!std::cout) throw std::runtime_error("output");
}
