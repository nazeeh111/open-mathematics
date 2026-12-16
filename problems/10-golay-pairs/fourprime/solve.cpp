// Aperiodic Golay pairs at 4p. Enumerate the exceptional first masks.
// x^i corresponds to bit i. See fourprime.tex for the two linear systems.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

namespace {
using W = std::uint64_t;
using B = __uint128_t;
constexpr W one(int i) { return W(1) << i; }
W reverse(W v) {
#if defined(__clang__)
    return __builtin_bitreverse64(v);
#else
    W r = 0;
    for (int i = 0; i < 64; ++i) { r = (r<<1) | (v&1); v >>= 1; }
    return r;
#endif
}
B mul(W a,W b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return vmull_p64(a,b);
#else
    B r = 0;
    for (; a; a &= a-1) r ^= B(b) << __builtin_ctzll(a);
    return r;
#endif
}
std::string hex(B n) {
    std::string out;
    do { out.push_back("0123456789abcdef"[n&15]); n >>= 4; } while (n);
    return std::string(out.rbegin(),out.rend());
}
template<class T> struct System {
    W basis[64]{};
    T origin[64],kernel[64];
    int nullity = 0;
    bool reduce(W v,T &x,bool insert) {
        while (v) {
            int i = __builtin_ctzll(v);
            if (!basis[i]) {
                if (insert) { basis[i] = v; origin[i] = x; }
                return false;
            }
            v ^= basis[i];
            x ^= origin[i];
        }
        return true;
    }
    void add(W v,T x) {
        if (reduce(v,x,true)) kernel[nullity++] = x;
    }
};
struct Job {
    int p, m;
    W mask;
    W fibres[64]{}, probes = 0, printed = 0;
    explicit Job(int length): p(length), m(p/2), mask(one(p)-1) {}
    void run(W code) {
        // F is a palindrome with zero endpoints. Index 0 (two-site runs)
        // is outside this enumeration. The central site occurs once.
        W left = code<<1;
        W f = left | (reverse(left)>>(64-p));
        W a = f ^ (0x3333333333333333ULL & mask);
        W b = reverse(a)>>(64-p);
        W c = a^(a<<1), e = b^(b<<1);
        // X=L + x^p (L+W). First solve the first p coefficients for L.
        System<W> low;
        for (int i = p-1; i > 0; --i)
            low.add(((c<<i) ^ (a&one(i))) & mask, one(i));
        fibres[low.nullity]++;
        // W is palindromic with central bit one. Unknowns are its m
        // mirror pairs and the coefficients on the kernel just found.
        System<B> high;
        for (int i=0; i<m; ++i) {
            W w = one(i) | one(p-1-i);
            W v = (W(mul(c,w)) ^ (b&w)) & mask;
            high.add(v,B(w)<<p);
        }
        for (int i=0; i<low.nullity; ++i) {
            W l = low.kernel[i];
            W v = (W(mul(c,l)>>p) ^ W(mul(c^e,l)) ^ (b&l)) & mask;
            high.add(v,B(l) | (B(l)<<p));
        }
        B x = B(one(m))<<p;
        if (!high.reduce(((c<<m) ^ (b&one(m))) & mask, x, false)) return;
        probes++;
        if (high.nullity > 24) throw std::runtime_error("large kernel");
        for (W i=0; i<one(high.nullity); ++i) {
            if (i) x ^= high.kernel[__builtin_ctzll(i)];
            std::cout << "pair " << code << ' ' << hex(x) << '\n';
            printed++;
        }
    }
};
}

int main(int argc,char **argv) {
    if (argc!=4) throw std::runtime_error("p begin end");
    const int p=std::stoi(argv[1]);
    const W a=std::stoull(argv[2]), b=std::stoull(argv[3]);
    if (p<5 || p>61 || p%4!=1 || !a || a>=b || b>one(p/2))
        throw std::runtime_error("range");
    Job job(p);
    for (W v=a; v<b; ++v) job.run(v);
    std::cout << "counts " << p << ' ' << a << ' ' << b << ' '
              << job.probes << ' ' << job.printed;
    W sum=0;
    for (int i=0; i<p; i++) {
        std::cout << ' ' << job.fibres[i]; sum+=job.fibres[i];
    }
    std::cout << '\n';
    if (sum!=b-a || !std::cout) throw std::runtime_error("incomplete");
}
