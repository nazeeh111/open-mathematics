// Independent polynomial-column rank check at 164; uses no lag incidence rows.
#include <array>
#include <cstdint>
#include <iostream>

using Word = std::uint64_t;
using Column = __uint128_t;

static Word reverse42(Word c) {
    Word rev=0;
    for (int i=0; i<42; ++i) rev=2*rev+((c>>i)&1);
    return rev;
}

static Column shift_low(Word bits, unsigned i) {
    constexpr Column low=(Column(1)<<103)-1;
    return i>=103 ? 0 : (Column(bits)<<i)&low;
}

static int dimension(Word b) {
    Word c=b^(b<<1)^(Word(1)<<41), rev=reverse42(c);
    std::array<Column,103> basis{};
    int rank=0;
    for (unsigned j=0; j<164; ++j) {
        if (j==0 || !(((b>>(j%41))&1)^((j/41)%2))) continue;
        Column v=shift_low(c,163-j)^shift_low(rev,j);
        while (v) {
            Word bottom=Word(v);
            unsigned pivot=bottom ? __builtin_ctzll(bottom) : 64+__builtin_ctzll(Word(v>>64));
            if (!basis[pivot]) {
                basis[pivot]=v;
                ++rank;
                break;
            }
            v^=basis[pivot];
        }
    }
    return 81-rank;
}

int main() {
    for (unsigned code=0; code<(1u<<20); ++code) {
        Word b=(Word(code)<<1)|1;
        for (int i=0; i<20; ++i) b|=((b>>i)&1)<<(40-i);
        int dim=dimension(b);
        if (dim) std::cout<<code<<" "<<dim<<"\n";
    }
}
