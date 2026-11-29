// Independent antipodal-fold evaluator for the odd half-length parity equation.
// Build on Apple Silicon: c++ -std=c++17 -O3 -march=armv8-a+crypto folded_cyclic.cpp -o folded_cyclic
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

using Word = std::uint64_t;
using Bits = __uint128_t;
using Poly = std::array<Word, 4>;
using Residue = std::array<Word, 3>;

static Bits bit(int i) { return Bits(1) << i; }

static int degree(Word x) { return 63 - __builtin_clzll(x); }
static int degree(Bits x) {
    Word hi = x >> 64;
    return hi ? 64 + degree(hi) : (x ? degree(Word(x)) : -1);
}

static Bits clmul(Word a, Word b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return vmull_p64(a, b);
#else
    Bits result = 0;
    while (b) {
        result ^= Bits(a) << __builtin_ctzll(b);
        b &= b - 1;
    }
    return result;
#endif
}

static Poly product(Bits a, Bits b) {
    Word al = a, ah = a >> 64, bl = b, bh = b >> 64;
    Bits lo = clmul(al, bl), hi = clmul(ah, bh);
    Bits middle = clmul(al ^ ah, bl ^ bh) ^ lo ^ hi;
    return {Word(lo), Word(lo >> 64) ^ Word(middle),
            Word(hi) ^ Word(middle >> 64), Word(hi >> 64)};
}

static Bits prefix(Bits a) {
    for (int shift = 1; shift < 128; shift *= 2) a ^= a << shift;
    return a;
}

static unsigned bitParity(Bits a) {
    return __builtin_parityll(Word(a) ^ Word(a >> 64));
}

static Bits tryInverse(Bits a, Bits modulus) {
    Bits b = modulus, u = 1, v = 0;
    int da = degree(a), db = degree(b);
    while (a && a != 1) {
        if (da < db) {
            std::swap(a, b);
            std::swap(da, db);
            std::swap(u, v);
        }
        int shift = da - db;
        a ^= b << shift;
        u ^= v << shift;
        da = degree(a);
    }
    if (!a) return 0;
    for (int du = degree(u); du >= degree(modulus); du = degree(u))
        u ^= modulus << (du - degree(modulus));
    return u;
}

static Word reflect(Word word, int width) {
#if defined(__aarch64__)
    Word out;
    asm("rbit %0, %1" : "=r"(out) : "r"(word));
    return out >> (64 - width);
#else
    Word out = 0;
    for (int i = 0; i < width; ++i) out = (out << 1) | ((word >> i) & 1);
    return out;
#endif
}

static std::string hex(Bits value) {
    static const char digits[] = "0123456789abcdef";
    std::string result;
    do {
        result.insert(result.begin(), digits[value & 15]);
        value >>= 4;
    } while (value);
    return "0x" + result;
}

struct Counts {
    Word folds = 0, noninvertible = 0, inconsistent = 0, affine = 0;
    Word lifted = 0, rejected = 0, feasible = 0, unknown = 0;
    std::array<Word, 27> consistentDimension{};
};

struct Evaluator {
    int p, n, m;
    Word halfMask;
    Bits ones, center;
    std::array<Bits, 26> ds{};

    explicit Evaluator(int prime)
        : p(prime), n(2 * p), m(p / 2), halfMask(bit(p) - 1),
          ones(bit(n) - 1), center(bit(n - 1)) {
        for (int i = 1; i <= m; ++i) {
            Bits half = bit(i) | bit(p - 1 - i);
            ds[i - 1] = half | (half << p);
        }
    }

    Word fold(Bits a) const { return (a ^ (a >> p)) & halfMask; }
    Word foldFor(Word seed) const {
        return seed | (Word(1) << m) | (reflect(seed, m) << (m + 1));
    }
    Bits selector(Word fold, Word low) const {
        return Bits(low) | (Bits(low ^ fold) << p);
    }
    Bits baseSelector(Word fold) const {
        // Fix first-half indices 1 through m to zero, and index 0 to one.
        Word high = reflect((~fold ^ 1) & ((Word(1) << m) - 1), m);
        return selector(fold, 1 | (high << (m + 1)));
    }
    Bits peer(Bits inv) const {
        // Multiply by x^(n-1) modulo x^n+1, then fix t_0=1 modulo J_n.
        Bits t = (inv >> 1) | ((inv & 1) << (n - 1));
        return (t & 1) ? t : (t ^ ones);
    }
    Word rotate(Word x, int shift) const {
        return ((x << shift) | (x >> (p - shift))) & halfMask;
    }

    // ST + J_n (S intersect T) + x^(n-1), in all ordinary coefficients.
    Poly defect(Bits s, Bits t) const {
        Poly raw = product(s, t);
        raw[(n - 1) / 64] ^= Word(1) << ((n - 1) % 64);
        Bits intersection = s & t;
        Bits low = prefix(intersection) & ones;
        Bits high = bitParity(intersection) ? (low ^ ones) : low;
        raw[0] ^= Word(low);
        raw[1] ^= Word(low >> 64);
        const int word = n / 64, offset = n % 64;
        raw[word] ^= Word(high << offset);
        raw[word + 1] ^= Word((high << offset) >> 64);
        if (word == 1) raw[3] ^= Word(high >> (128 - offset));
        return raw;
    }

    Residue project(Poly raw) const {
        // K^3 = 1 + x^p + x^(2p) + x^(3p). The quotient has degree < p.
        const int boundary = 3 * p, idx = boundary / 64, rem = boundary % 64;
        Word quotient = raw[idx] >> rem;
        if (idx < 3) quotient |= raw[idx + 1] << (64 - rem);
        raw[idx] &= (Word(1) << rem) - 1;
        for (int i = idx + 1; i < 3; ++i) raw[i] = 0;
        raw[0] ^= quotient;
        raw[p / 64] ^= quotient << (p % 64);
        if (p % 64) raw[p / 64 + 1] ^= quotient >> (64 - p % 64);
        raw[2 * p / 64] ^= quotient << (2 * p % 64);
        if (2 * p % 64) raw[2 * p / 64 + 1] ^= quotient >> (64 - 2 * p % 64);
        return {raw[0], raw[1], raw[2]};
    }

    std::vector<std::pair<Bits, Bits>> evaluate(Word seed, Counts& count, bool audit = false) const {
        ++count.folds;
        const Word d = foldFor(seed);
        const Bits s0 = baseSelector(d);
        const Bits inv = tryInverse(s0, ones);
        if (!inv) {
            ++count.noninvertible;
            return {};
        }
        // T is fixed modulo J_n by ST = x^(n-1) there. If S changes by
        // K b then T changes by K c, with c = b (T_0 / S_0) modulo Phi.
        // The two lifted representatives differ by J_n, so c(0)=0
        // uniquely normalizes the representative.
        const Bits t0 = peer(inv);
        const Word e = fold(t0);
        const Bits multiplyBy = clmul(fold(inv), e);
        const Word multiplier = (multiplyBy ^ (multiplyBy >> p)) & halfMask;

        Residue rhs = project(defect(s0, t0));
        std::array<Residue, 159> pivots;
        std::array<std::uint32_t, 159> pivMasks{};
        std::array<std::uint32_t, 26> kernel;
        std::array<Bits, 26> dt;
        int dimension = 0;

        auto eliminate = [&](Residue row, std::uint32_t& mask, bool insert) {
            for (int j = 2; j >= 0; --j) {
                while (row[j]) {
                    int k = j * 64 + degree(row[j]);
                    if (pivMasks[k] == 0) {
                        if (insert) {
                            pivots[k] = row;
                            pivMasks[k] = mask;
                        }
                        return false;
                    }
                    for (int l = 0; l <= j; ++l) row[l] ^= pivots[k][l];
                    mask ^= pivMasks[k];
                }
            }
            return true;
        };

        // The lifted defect is affine modulo K^3. For distinct columns,
        // its quadratic coefficient is K^2 times
        // b_i c_j + b_j c_i + Phi ((b_i & c_j) + (b_j & c_i)).
        // The factor multiplying K^2 vanishes modulo Phi
        // by c = b (T_0 / S_0), and at x=1 by palindromicity of b,c.
        for (int i = 0; i < m; ++i) {
            int a = i + 1, b = p - 1 - a;
            Word half = rotate(multiplier, a);
            if (a != b) half ^= rotate(multiplier, b);
            if (half & 1) half ^= halfMask;
            dt[i] = Bits(half) | (Bits(half) << p);
            Residue column = project(defect(s0 ^ ds[i], t0 ^ dt[i]));
            for (int j = 0; j < 3; ++j) column[j] ^= rhs[j];
            std::uint32_t mask = 1u << i;
            if (eliminate(column, mask, true)) kernel[dimension++] = mask;
        }

        std::uint32_t particular = 0;
        if (!eliminate(rhs, particular, false)) {
            ++count.inconsistent;
            return {};
        }
        ++count.affine;
        ++count.consistentDimension[dimension];

        auto translate = [&](std::uint32_t mask) {
            std::pair<Bits, Bits> change{};
            while (mask) {
                int i = __builtin_ctz(mask);
                change.first ^= ds[i];
                change.second ^= dt[i];
                mask &= mask - 1;
            }
            return change;
        };
        auto change = translate(particular);
        Bits s = s0 ^ change.first, t = t0 ^ change.second;
        std::array<std::pair<Bits, Bits>, 26> generators;
        for (int i = 0; i < dimension; ++i) generators[i] = translate(kernel[i]);
        std::vector<std::pair<Bits, Bits>> solutions;
        for (Word i = 0; i < (Word(1) << dimension); ++i) {
            if (i) {
                const auto& [dS, dT] = generators[__builtin_ctzll(i)];
                s ^= dS;
                t ^= dT;
            }
            ++count.lifted;
            Poly raw = defect(s, t);
            if (raw != Poly{}) {
                if (audit && project(raw) != Residue{})
                    throw std::logic_error("nonzero projected defect after affine solve");
                ++count.rejected;
                continue;
            }
            if (!(s & 1) || !(t & 1) || fold(s) != d || fold(t) != e)
                throw std::logic_error("invalid normalized selector or fold");
            ++count.feasible;
            solutions.emplace_back(s, t);
        }
        return solutions;
    }
};

int main(int argc, char** argv) {
    if (argc < 4 || argc > 5) {
        std::cerr << "Usage: folded_cyclic half-length begin-seed end-seed [--emit]\n";
        return 2;
    }
    int p = std::stoi(argv[1]);
    Word begin = std::stoull(argv[2]), end = std::stoull(argv[3]);
    bool emit = argc == 5 && std::string(argv[4]) == "--emit";
    if ((p < 3 || p > 53 || !(p & 1)) || begin > end || end > (Word(1) << (p / 2)) ||
        (argc == 5 && !emit)) return 2;
    Evaluator evaluator(p);
    Counts counts;
    for (Word seed = begin; seed < end; ++seed)
        for (const auto& [s, t] : evaluator.evaluate(seed, counts, emit))
            if (emit) std::cout << "solution " << seed << ' ' << hex(s)
                                << ' ' << hex(t) << '\n';
    std::cout << "range " << p << ' ' << begin << ' ' << end << '\n'
              << "folds " << counts.folds << '\n'
              << "noninvertible " << counts.noninvertible << '\n'
              << "inconsistent " << counts.inconsistent << '\n'
              << "affine " << counts.affine << '\n'
              << "lifted " << counts.lifted << '\n'
              << "rejected " << counts.rejected << '\n'
              << "feasible " << counts.feasible << '\n'
              << "unknown " << counts.unknown << '\n';
    for (int d = 0; d <= p / 2; ++d)
        if (counts.consistentDimension[d])
            std::cout << "affine_dimension " << d << ' ' << counts.consistentDimension[d] << '\n';
}
