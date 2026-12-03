// Enumerate the two dephased center representatives in the antipodal fold test.
// Each line contains the center (0 or 1) and one hexadecimal cyclic mask X.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = __uint128_t;
using Word = std::uint64_t;

static int highest(Mask x) {
    Word hi = static_cast<Word>(x >> 64);
    return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll(static_cast<Word>(x));
}

static std::string hexmask(Mask value) {
    static const char digits[] = "0123456789abcdef";
    std::string s;
    do {
        s.insert(s.begin(), digits[static_cast<unsigned>(value & 15)]);
        value >>= 4;
    } while (value);
    return s;
}

struct Ring {
    int p;
    Mask mask;
    explicit Ring(int degree) : p(degree), mask((Mask(1) << degree) - 1) {}

    Mask rotate(Mask f, int k) const {
        return ((f << k) & mask) | (f >> (p-k));
    }

    Mask opposite_pair(int j) const {
        return (Mask(1) << j) | (Mask(1) << (p-j));
    }
};

struct LinearSystem {
    std::array<Mask,128> pivots{};
    std::array<Word,128> lifts{};
    std::vector<Word> nullspace;

    void insert(Mask col, Word lift) {
        while (col) {
            int j = highest(col);
            if (!pivots[j]) {
                pivots[j] = col;
                lifts[j] = lift;
                return;
            }
            col ^= pivots[j];
            lift ^= lifts[j];
        }
        nullspace.push_back(lift);
    }

    bool preimage(Mask target, Word &lift) const {
        lift = 0;
        while (target) {
            int j = highest(target);
            if (!pivots[j]) return false;
            target ^= pivots[j];
            lift ^= lifts[j];
        }
        return true;
    }
};

static std::vector<Mask> mirror_differences(const Ring &r, int h, int center) {
    std::array<bool,128> visited{};
    std::vector<Mask> basis;
    LinearSystem image;
    for (int i = 0; i < r.p; ++i) {
        if (visited[i]) continue;
        int j = i;
        Mask col = 0;
        do {
            visited[j] = true;
            const int pos = (center+j)%r.p;
            col ^= (Mask(1)<<pos) ^ (Mask(1)<<((r.p-pos)%r.p));
            j = j*h%r.p;
        } while (j != i);
        Word ignored;
        if (!image.preimage(col,ignored)) {
            image.insert(col,0);
            basis.push_back(col);
        }
    }
    return basis;
}

static Mask mask_from_coords(const Ring &r, Word x) {
    Mask result = 1;
    while (x) {
        const int j = __builtin_ctzll(x)+1;
        result ^= r.opposite_pair(j);
        x &= x-1;
    }
    return result;
}

static void solve(const Ring &r, int h, int center) {
    const auto basis = mirror_differences(r,h,center);
    const Word count = Word(1)<<basis.size();
    const int m = r.p/2;
    Mask coeff = 0;
    Word outputs = 0;
    for (Word i=0;i<count;++i) {
        if (i) coeff ^= basis[__builtin_ctzll(i)];
        LinearSystem system;
        for (int j=1;j<=m;++j) {
            const Mask col = r.opposite_pair((2*j)%r.p) ^
                             r.rotate(coeff,j) ^ r.rotate(coeff,r.p-j);
            system.insert(col,Word(1)<<(j-1));
        }
        Word assignment;
        if (!system.preimage(coeff,assignment)) continue;
        const Word size = Word(1)<<system.nullspace.size();
        for (Word k=0;k<size;++k) {
            if (k) assignment ^= system.nullspace[__builtin_ctzll(k)];
            std::cout << center << ' ' << hexmask(mask_from_coords(r,assignment)) << '\n';
        }
        outputs += size;
    }
    std::cerr << "center " << center << " coefficients " << count
              << " roots " << outputs << '\n';
}

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    const int p=std::stoi(argv[1]);
    int h;
    switch(p) {
        case 89: h=2; break;
        case 101: h=87; break;
        case 113: h=49; break;
        default: return 2;
    }
    std::ios::sync_with_stdio(false);
    const Ring r(p);
    solve(r,h,0);
    solve(r,h,1);
}
