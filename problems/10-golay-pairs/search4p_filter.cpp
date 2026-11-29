// Optional parity-rank accelerator for search4p.py. Bit positions are unchanged.
#include <array>
#include <cstdint>

using Words = std::array<uint64_t, 3>;

static Words shift(Words value, int offset) {
    Words out{};
    int distance = offset < 0 ? -offset : offset;
    int whole = distance / 64, part = distance % 64;
    for (int i = 0; i < 3; ++i) {
        int j = offset < 0 ? i + whole : i - whole;
        if (j < 0 || j > 2) continue;
        if (offset < 0) {
            out[i] = value[j] >> part;
            if (part && j < 2) out[i] |= value[j+1] << (64-part);
        } else {
            out[i] = value[j] << part;
            if (part && j > 0) out[i] |= value[j-1] >> (64-part);
        }
    }
    return out;
}

// -1 = inconsistent. Otherwise the exact normalized partition dimension.
extern "C" int partition_dimension(int n, uint64_t lo, uint64_t mid, uint64_t hi) {
    if (n < 1 || n > 192 || !(lo & 1)) return -2;
    Words s{lo,mid,hi};
    std::array<Words,192> pivots{};
    std::array<bool,192> rhs{};
    pivots[0][0] = 1; // Normalize by exchanging the two supports.
    int rank = 1;
    for (int k = 1; k < n; ++k) {
        Words starts = shift(s,-k);
        bool target = false;
        for (int i=0; i<3; ++i) {
            starts[i] &= s[i];
            target ^= __builtin_parityll(starts[i]);
        }
        Words row = shift(starts,k);
        for (int i=0; i<3; ++i) row[i] ^= starts[i];
        while (true) {
            int slot = row[2] ? 2 : (row[1] ? 1 : (row[0] ? 0 : -1));
            if (slot < 0) {
                if (target) return -1;
                break;
            }
            int p = 64*slot + 63-__builtin_clzll(row[slot]);
            if (!pivots[p][slot]) {
                pivots[p] = row;
                rhs[p] = target;
                ++rank;
                break;
            }
            for (int i=0; i<=slot; ++i) row[i] ^= pivots[p][i];
            target ^= rhs[p];
        }
    }
    return __builtin_popcountll(lo)+__builtin_popcountll(mid)+__builtin_popcountll(hi)-rank;
}
