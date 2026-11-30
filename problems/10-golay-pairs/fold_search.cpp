// Exact fold lift, n=2p, for p=5,13,29,53,61. C++17, unsigned __int128.
// Shards enumerate fold seeds [start,end); no symmetry quotient is taken.
// ARM build: c++ -O3 -std=c++17 -march=armv8-a+crypto fold_search.cpp -o fold_search.local
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#define FOLD_PMULL 1
#endif

// A selector uses at most 122 bits; its ordinary product uses at most 243.
// Fold words and Gaussian rows use at most 61 bits; variable combinations use 30.
constexpr int kMaxHalfLength = 61;
constexpr int kMaxVariables = kMaxHalfLength / 2;
constexpr int kFoldWordBits = 64;
constexpr int kCombinationBits = 32;
constexpr std::array<int, 5> kSupportedHalfLengths{5, 13, 29, 53, 61};
static_assert(2 * kMaxHalfLength < 128);
static_assert(4 * kMaxHalfLength <= 256);
static_assert(kMaxHalfLength < kFoldWordBits);
static_assert(kMaxVariables < kCombinationBits);

using U128 = __uint128_t;
struct Wide { U128 low = 0, high = 0; };

U128 one(int i) { return U128(1) << i; }
U128 mask(int width) { return one(width) - 1; }
int degree(U128 value) {
    uint64_t high = value >> 64;
    return high ? 127 - __builtin_clzll(high)
                : value ? 63 - __builtin_clzll(uint64_t(value)) : -1;
}
std::string decimal(U128 value) {
    if (!value) return "0";
    std::string result;
    while (value) { result += char('0' + value % 10); value /= 10; }
    return std::string(result.rbegin(), result.rend());
}
U128 portable64(uint64_t a, uint64_t b) {
    U128 result = 0;
    while (b) {
        int shift = __builtin_ctzll(b);
        result ^= U128(a) << shift;
        b &= b - 1;
    }
    return result;
}
U128 multiply64(uint64_t a, uint64_t b) {
#ifdef FOLD_PMULL
    auto product = vmull_p64(poly64_t(a), poly64_t(b));
    auto words = vreinterpretq_u64_p128(product);
    return U128(vgetq_lane_u64(words, 0)) | (U128(vgetq_lane_u64(words, 1)) << 64);
#else
    return portable64(a, b);
#endif
}
Wide multiply(U128 a, U128 b) {
    U128 low = multiply64(uint64_t(a), uint64_t(b));
    U128 high = multiply64(uint64_t(a >> 64), uint64_t(b >> 64));
    U128 cross = multiply64(uint64_t(a) ^ uint64_t(a >> 64),
                             uint64_t(b) ^ uint64_t(b >> 64)) ^ low ^ high;
    return {low ^ (cross << 64), high ^ (cross >> 64)};
}
Wide operator^(Wide a, Wide b) { return {a.low ^ b.low, a.high ^ b.high}; }
bool zero(Wide value) { return !value.low && !value.high; }
U128 shifted(Wide value, int count) {
    if (!count) return value.low;
    if (count < 128) return (value.low >> count) | (value.high << (128 - count));
    return value.high >> (count - 128);
}

// Modulo J_n, x^n=1. Canonical representatives have degree less than n-1.
U128 moduloJ(Wide value, int n) {
    U128 result = (value.low & mask(n)) ^ shifted(value, n);
    if (result & one(n - 1)) result ^= mask(n);
    return result;
}
U128 inverse(U128 a, U128 modulus) {
    U128 b = modulus, u = 1, v = 0;
    while (a) {
        if (a == 1) {
            if (degree(u) >= degree(modulus)) u ^= modulus;
            return u;
        }
        int shift = degree(a) - degree(b);
        if (shift < 0) {
            std::swap(a, b); std::swap(u, v); shift = -shift;
        }
        a ^= b << shift;
        // Extended Euclid keeps coefficient degrees at most deg(modulus).
        // Check this bound before the shift, including at the largest length.
        if (v && degree(v) + shift >= 128)
            throw std::runtime_error("inverse coefficient exceeds storage");
        u ^= v << shift;
    }
    return 0;
}
uint64_t rotate(uint64_t value, int count, int p) {
    if (!count) return value;
    return ((value << count) | (value >> (p - count))) & uint64_t(mask(p));
}

struct Case {
    int p, n, h;
    U128 j, top, s, t, multiplier;
    std::array<U128, kMaxVariables> ds{}, dt{};
    bool valid;

    Case(int prime, uint64_t seed) : p(prime), n(2 * p), h(p / 2),
                                     j(mask(n)), top(one(n - 1)) {
        uint64_t fold = uint64_t(1) << h;
        for (int i = 0; i < h; ++i) {
            if ((seed >> i) & 1) fold |= (uint64_t(1) << i) | (uint64_t(1) << (p - 1 - i));
        }
        U128 low = 1;
        for (int i = 0; i < h; ++i) {
            if (bool(low & one(i)) ^ bool(fold & (uint64_t(1) << i)) ^ true)
                low |= one(p - 1 - i);
        }
        s = low | ((low ^ fold) << p);
        U128 inv = inverse(s, j);
        valid = inv != 0;
        if (!valid) return;
        // Multiplication by x^(n-1) is cyclic rotation by one place right.
        t = (inv >> 1) | ((inv & 1) << (n - 1));
        if (t & one(n - 1)) t ^= j;
        if (!(t & 1)) t ^= j;
        multiplier = moduloJ(multiply(inv, t), n);
        uint64_t foldedMultiplier = uint64_t((multiplier & mask(p)) ^ (multiplier >> p));
        for (int index = 0; index < h; ++index) {
            int i = index + 1, other = p - 1 - i;
            U128 half = one(i) | one(other);
            ds[index] = half | (half << p);
            uint64_t g = rotate(foldedMultiplier, i, p);
            if (other != i) g ^= rotate(foldedMultiplier, other, p);
            if (g & 1) g ^= uint64_t(mask(p));
            dt[index] = U128(g) | (U128(g) << p);
        }
    }

    Wide defect(U128 a, U128 b) const {
        Wide result = multiply(a, b) ^ multiply(j, a & b);
        result.low ^= top;
        return result;
    }

    // K=1+x^p, K^3=1+x^p+x^(2p)+x^(3p). The reciprocal
    // selector defect is divisible by K^2, so its residue is K^2*d,
    // deg(d)<p. Assert that divisibility rather than silently assuming it.
    uint64_t compressed(Wide value) const {
        U128 chunkMask = mask(p);
        uint64_t a0 = uint64_t(value.low & chunkMask);
        uint64_t a1 = uint64_t(shifted(value, p) & chunkMask);
        uint64_t a2 = uint64_t(shifted(value, 2 * p) & chunkMask);
        uint64_t a3 = uint64_t(shifted(value, 3 * p) & chunkMask);
        if ((a1 ^ a3) || ((a0 ^ a3) != (a2 ^ a3)))
            throw std::runtime_error("defect is not divisible by K^2");
        return a0 ^ a3;
    }
};

struct Stats {
    uint64_t folds = 0, nonunit = 0, rejected = 0, feasible = 0;
    uint64_t candidates = 0, exact = 0, nonexact = 0;
    std::array<uint64_t, kMaxVariables + 1> kernel{}, acceptedKernel{};
};

void runFold(int p, uint64_t seed, bool emit, bool details, Stats& stats) {
    ++stats.folds;
    Case current(p, seed);
    if (!current.valid) { ++stats.nonunit; return; }
    std::array<uint64_t, kFoldWordBits> pivots{};
    std::array<uint32_t, kFoldWordBits> combinations{};
    std::array<uint32_t, kMaxVariables> kernel{};
    int dimension = 0;
    uint64_t rhs = current.compressed(current.defect(current.s, current.t));
    for (int i = 0; i < current.h; ++i) {
        uint64_t column = rhs ^ current.compressed(
            current.defect(current.s ^ current.ds[i], current.t ^ current.dt[i]));
        uint32_t combination = uint32_t(1) << i;
        while (column) {
            int pivot = 63 - __builtin_clzll(column);
            if (!pivots[pivot]) {
                pivots[pivot] = column;
                combinations[pivot] = combination;
                break;
            }
            column ^= pivots[pivot];
            combination ^= combinations[pivot];
        }
        if (!column) kernel[dimension++] = combination;
    }
    ++stats.kernel[dimension];
    uint32_t solution = 0;
    while (rhs) {
        int pivot = 63 - __builtin_clzll(rhs);
        if (!pivots[pivot]) {
            ++stats.rejected;
            if (details) std::cout << "{\"type\":\"fold\",\"seed\":" << seed
                                   << ",\"feasible\":false,\"dimension\":" << dimension << "}\n";
            return;
        }
        rhs ^= pivots[pivot];
        solution ^= combinations[pivot];
    }
    ++stats.feasible;
    ++stats.acceptedKernel[dimension];
    if (details) std::cout << "{\"type\":\"fold\",\"seed\":" << seed
                           << ",\"feasible\":true,\"dimension\":" << dimension
                           << ",\"solution\":" << solution << "}\n";
    U128 a = current.s, b = current.t;
    for (int i = 0; i < current.h; ++i) {
        if ((solution >> i) & 1) { a ^= current.ds[i]; b ^= current.dt[i]; }
    }
    std::array<U128, kMaxVariables> da{}, db{};
    for (int i = 0; i < dimension; ++i) {
        for (int k = 0; k < current.h; ++k) {
            if ((kernel[i] >> k) & 1) { da[i] ^= current.ds[k]; db[i] ^= current.dt[k]; }
        }
    }
    for (uint64_t index = 0; index < (uint64_t(1) << dimension); ++index) {
        if (index) { int changed = __builtin_ctzll(index); a ^= da[changed]; b ^= db[changed]; }
        ++stats.candidates;
        if (!zero(current.defect(a, b))) { ++stats.nonexact; continue; }
        ++stats.exact;
        if (emit) std::cout << "{\"type\":\"survivor\",\"p\":" << p
                            << ",\"seed\":" << seed << ",\"S\":\"" << decimal(a)
                            << "\",\"T\":\"" << decimal(b) << "\"}\n";
    }
}

void selfTest() {
    uint64_t state = 106;
    auto random = [&]() { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; };
    for (int i = 0; i < 1000; ++i) {
        uint64_t a = random(), b = random();
        if (multiply64(a, b) != portable64(a, b))
            throw std::runtime_error("carryless multiplication test failed");
    }
    for (int p : kSupportedHalfLengths) {
        for (int i = 0; i < 100; ++i) {
            uint64_t seed = random() & ((uint64_t(1) << (p / 2)) - 1);
            Case current(p, seed);
            if (!current.valid) continue;
            // x^(n-1) has remainder J_n+x^(n-1).
            if (moduloJ(multiply(current.s, current.t), 2 * p) != mask(2 * p - 1))
                throw std::runtime_error("inverse test failed");
            for (int k = 0; k < current.h; ++k) {
                U128 expected = moduloJ(multiply(current.ds[k], current.multiplier), 2 * p);
                if (expected & 1) expected ^= mask(2 * p);
                if (expected != current.dt[k]) throw std::runtime_error("rotation column test failed");
            }
            U128 a = current.s, b = current.t;
            uint64_t expected = current.compressed(current.defect(a, b));
            for (int k = 0; k < current.h; ++k) {
                if (random() & 1) {
                    expected ^= current.compressed(current.defect(current.s, current.t)) ^
                                current.compressed(current.defect(current.s ^ current.ds[k],
                                                                   current.t ^ current.dt[k]));
                    a ^= current.ds[k]; b ^= current.dt[k];
                }
            }
            if (current.compressed(current.defect(a, b)) != expected)
                throw std::runtime_error("compressed affinity test failed");
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: fold_search p start end [--emit] [--details]\n";
        return 2;
    }
    int p = std::stoi(argv[1]);
    uint64_t start = std::stoull(argv[2]), end = std::stoull(argv[3]);
    bool emit = false, details = false;
    for (int i = 4; i < argc; ++i) {
        std::string argument = argv[i];
        if (argument == "--emit") emit = true;
        else if (argument == "--details") details = true;
        else throw std::runtime_error("unknown option");
    }
    bool supported = false;
    for (int allowed : kSupportedHalfLengths) supported |= p == allowed;
    // Validate p before shifting: an invalid caller value must not reach a shift.
    if (!supported || start > end || end > (uint64_t(1) << (p / 2)))
        throw std::runtime_error("invalid shard");
    selfTest();
    Stats stats;
    auto begin = std::chrono::steady_clock::now();
    for (uint64_t seed = start; seed < end; ++seed) runFold(p, seed, emit, details, stats);
    double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
    std::cout << "{\"type\":\"summary\",\"p\":" << p << ",\"start\":" << start
              << ",\"end\":" << end << ",\"folds\":" << stats.folds
              << ",\"nonunit\":" << stats.nonunit << ",\"rejected\":" << stats.rejected
              << ",\"feasible_folds\":" << stats.feasible << ",\"candidates\":" << stats.candidates
              << ",\"exact_survivors\":" << stats.exact << ",\"nonexact\":" << stats.nonexact
              << ",\"seconds\":" << seconds << ",\"folds_per_second\":" << stats.folds / seconds
#ifdef FOLD_PMULL
              << ",\"backend\":\"ARM_PMULL\""
#else
              << ",\"backend\":\"portable\""
#endif
              << ",\"kernel_dimensions\":{";
    bool comma = false;
    for (int i = 0; i <= kMaxVariables; ++i) if (stats.kernel[i]) {
        if (comma) std::cout << ',';
        std::cout << '\"' << i << "\":" << stats.kernel[i]; comma = true;
    }
    std::cout << "}}\n";
}
