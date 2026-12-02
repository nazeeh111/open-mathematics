// Read normalized affine half-row bases supplied by central_count.py.
// Compute the number of solutions of AB = J(A intersect B) modulo 2.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

using Bits = __uint128_t;
using Word = std::uint64_t;

static Bits read_bits() {
    std::string value;
    if (!(std::cin >> value)) throw std::runtime_error("missing mask");
    Bits bits = 0;
    for (char c : value) {
        auto pos = std::string("0123456789abcdef").find(c);
        if (pos == std::string::npos) throw std::runtime_error("invalid hex");
        bits = 16 * bits + pos;
    }
    return bits;
}

static Bits mul64(Word a, Word b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return Bits(vmull_p64(a,b));
#else
    Bits out = 0;
    while (a) {
        out ^= Bits(b) << __builtin_ctzll(a);
        a &= a-1;
    }
    return out;
#endif
}

static Bits image(Bits a, Bits b, Bits mask) {
    Bits low = mul64(Word(a), Word(b));
    Bits cross = mul64(Word(a>>64),Word(b)) ^ mul64(Word(b>>64),Word(a));
    Bits prefix = a & b;
    for (int shift=1;shift<128;shift*=2) prefix ^= prefix << shift;
    return (low ^ (cross << 64) ^ prefix) & mask;
}

static int degree(Bits v) {
    return v>>64 ? 127-__builtin_clzll(Word(v>>64)) : 63-__builtin_clzll(Word(v));
}

static std::string hex_bits(Bits value) {
    std::string out;
    do { out += "0123456789abcdef"[unsigned(value & 15)]; value >>= 4; } while (value);
    std::reverse(out.begin(),out.end());
    return out;
}

int main(int argc,char** argv) {
    const bool emit = argc==2 && std::string(argv[1])=="--emit";
    int width, n, m;
    while (std::cin >> width >> n >> m) {
        if (width < 2 || width > 110 || n < 0 || n > 60 || m < 0 || m > 60)
            throw std::runtime_error("invalid dimensions");
        Bits a = read_bits(), b = read_bits();
        std::vector<Bits> da(n), db(m);
        for (auto& v: da) v = read_bits();
        for (auto& v: db) v = read_bits();
        const bool swapped = n > m;
        if (swapped) { std::swap(n,m); std::swap(a,b); da.swap(db); }
        const Bits mask = (Bits(1)<<width)-1;
        // Keep image columns in Gray-code order, using bilinearity.
        std::vector<Bits> columns;
        db.push_back(b);
        for (auto delta:db) columns.push_back(image(a,delta,mask));
        std::vector<std::vector<Bits>> changes(n);
        for (int j=0;j<n;++j)
            for (auto delta:db) changes[j].push_back(image(da[j],delta,mask));
        const int p=width/2;
        const Bits half=(Bits(1)<<p)-1;
        Bits alternating=0, double_blocks=0;
        for (int j=0;j<width;++j) {
            if (j%2==0) alternating|=Bits(1)<<j;
            if (j%4<2) double_blocks|=Bits(1)<<j;
        }
        auto regular=[&](Bits v,bool is_a) {
            return is_a ? v==half || v==alternating : v==mask || v==double_blocks;
        };
        Bits fixed=a;
        Bits total = 0;
        for (Word i=0;i<(Word(1)<<n);++i) {
            if (i) {
                fixed^=da[__builtin_ctzll(i)];
                const auto& update=changes[__builtin_ctzll(i)];
                for (int j=0;j<=m;++j) columns[j]^=update[j];
            }
            if (emit && regular(fixed,!swapped)) continue;
            std::array<Bits,110> piv{};
            std::array<Word,110> labels{};
            std::vector<Word> free;
            Word particular=0;
            bool consistent=false;
            int rank=0;
            for (int j=0;j<=m;++j) {
                Bits v=columns[j];
                Word code=j<m ? Word(1)<<j : 0;
                while (v) {
                    int k=degree(v);
                    if (!piv[k]) {
                        if (j<m) { piv[k]=v; if (emit) labels[k]=code; ++rank; }
                        break;
                    }
                    v^=piv[k];
                    if (emit) code^=labels[k];
                }
                if (j==m && !v) {
                    total += Bits(1)<<(m-rank);
                    consistent=true; particular=code;
                } else if (emit && j<m && !v) free.push_back(code);
            }
            if (emit && consistent) {
                Word code=particular;
                for (Word t=0;t<(Word(1)<<free.size());++t) {
                    if (t) code^=free[__builtin_ctzll(t)];
                    Bits variable=b;
                    for (Word bits=code;bits;bits&=bits-1) variable^=db[__builtin_ctzll(bits)];
                    if (!regular(variable,swapped))
                        std::cout << hex_bits(swapped?variable:fixed) << ' '
                                  << hex_bits(swapped?fixed:variable) << '\n';
                }
            }
        }
        if (!emit) std::cout << Word(total>>64) << ' ' << Word(total) << '\n';
    }
}
