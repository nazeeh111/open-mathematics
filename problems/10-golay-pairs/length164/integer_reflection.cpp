// Homogeneous parity constraints on the two signed supports at length 164.
#include <array>
#include <cstdint>
#include <iostream>

using Word = std::uint64_t;
using Row = __uint128_t;
constexpr int p = 41;
constexpr Word mask = (Word(1) << p) - 1;

int kernel_dimension(Word b) {
    // Four physical blocks, with one occupied position in each congruence
    // class modulo 41 in each half. Zero extensions implement ordinary lags.
    std::array<Word, 9> blocks = {b, mask ^ b, b, mask ^ b};
    std::array<Row, 2*p> pivots{};
    int rank = 0;
    for (int lag = 4*p-1; lag > 0; --lag) {
        const int q = lag / p, r = lag % p;
        std::array<Word, 4> incidence{};
        for (int j = 0; j+q < 4; ++j) {
            Word later = (blocks[j+q] >> r) | (blocks[j+q+1] << (p-r));
            Word starts = blocks[j] & later;
            incidence[j] ^= starts;
            incidence[j+q] ^= (starts << r) & mask;
            if (j+q+1 < 4) incidence[j+q+1] ^= starts >> (p-r);
        }
        Row row = Row(incidence[0] ^ incidence[1])
                | (Row(incidence[2] ^ incidence[3]) << p);
        row &= ~Row(1); // normalized first sparse partition bit
        while (row) {
            Word high = Word(row >> 64);
            int pivot = high ? 127 - __builtin_clzll(high) : 63 - __builtin_clzll(Word(row));
            if (!pivots[pivot]) {
                pivots[pivot] = row;
                ++rank;
                break;
            }
            row ^= pivots[pivot];
        }
        if (rank == 2*p-1) break;
    }
    return 2*p-1-rank;
}

int main() {
    unsigned exceptional=0;
    for (unsigned code=0; code<(1u<<20); ++code) {
        Word b=1 | (Word(1)<<40);
        for (int j=1; j<=20; ++j)
            if (code&(1u<<(j-1))) b |= (Word(1)<<j) | (Word(1)<<(40-j));
        int dimension=kernel_dimension(b);
        if (dimension) {
            ++exceptional;
            std::cout<<code<<" "<<dimension<<"\n";
        }
    }
    std::cerr<<"1048576 first selectors, "<<exceptional<<" with extra partners\n";
}
