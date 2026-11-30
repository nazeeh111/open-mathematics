// Raw exact fold lift for length 130. The low bit is the constant coefficient.
// No symmetry quotient: enumerate every seed in the half-open requested range.
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#define FOLD_PMULL 1
#endif

using Word = std::uint64_t;
using Half = __uint128_t;
using Combination = std::uint32_t;
constexpr int p = 65;
constexpr int n = 130;
constexpr int variables = 32;
constexpr Word seedCount = Word(1) << variables;
constexpr Half halfMask = (Half(1) << p) - 1;

// Selector coefficients 0..127 are in low, with coefficients 128..129 in high.
// Products have up to 259 bits, so their last three coefficients are separate.
struct Selector {
    Half low = 0;
    Word high = 0;
    bool operator==(Selector other) const { return low == other.low && high == other.high; }
};
struct Product {
    Half low = 0;
    Half high = 0;
    Word top = 0;
};

constexpr Selector ones{~Half(0), 3};
constexpr Selector center{0, 2};
constexpr Selector one{1, 0};

static Selector operator^(Selector a, Selector b) {
    return {a.low ^ b.low, a.high ^ b.high};
}
static Selector operator&(Selector a, Selector b) {
    return {a.low & b.low, a.high & b.high};
}
static Selector& operator^=(Selector& a, Selector b) {
    return a = a ^ b;
}
static Product operator^(Product a, Product b) {
    return {a.low ^ b.low, a.high ^ b.high, a.top ^ b.top};
}
static bool zero(Selector value) { return !(value.low | value.high); }
static bool zero(Product value) { return !(value.low | value.high | value.top); }

static int degree(Half value) {
    Word high = value >> 64;
    return high ? 127 - __builtin_clzll(high)
                : value ? 63 - __builtin_clzll(Word(value)) : -1;
}
static int degree(Selector value) {
    return value.high ? 191 - __builtin_clzll(value.high) : degree(value.low);
}
static Selector shiftLeft(Selector x, int shift) {
    if (!shift) return x;
    if (shift < 128) {
        Word top = x.low >> (128 - shift);
        if (shift < 64) top ^= x.high << shift;
        return {x.low << shift, top};
    }
    return {0, Word(x.low) << (shift - 128)};
}
static Half extract(Product value, int shift) {
    if (!shift) return value.low;
    if (shift < 128) return (value.low >> shift) | (value.high << (128 - shift));
    return (value.high >> (shift - 128)) | (Half(value.top) << (256 - shift));
}

static Half portableMultiply(Word a, Word b) {
    Half result = 0;
    while (b) {
        result ^= Half(a) << __builtin_ctzll(b);
        b &= b - 1;
    }
    return result;
}
static Half multiply64(Word a, Word b) {
#ifdef FOLD_PMULL
    auto parts = vreinterpretq_u64_p128(vmull_p64(poly64_t(a), poly64_t(b)));
    return Half(vgetq_lane_u64(parts, 0)) | (Half(vgetq_lane_u64(parts, 1)) << 64);
#else
    return portableMultiply(a, b);
#endif
}
static Half multiplyTop(Half low, Word top) {
    return (low & (Half(0) - (top & 1))) ^ ((low << 1) & (Half(0) - (top >> 1)));
}
static Product multiply(Selector a, Selector b) {
    Half lo = multiply64(Word(a.low), Word(b.low));
    Half hi = multiply64(a.low >> 64, b.low >> 64);
    Half cross = multiply64(Word(a.low) ^ Word(a.low >> 64),
                            Word(b.low) ^ Word(b.low >> 64)) ^ lo ^ hi;
    Half tail = multiplyTop(a.low, b.high) ^ multiplyTop(b.low, a.high);
    Word top = Word(multiplyTop(a.high, b.high)) ^
               (Word(a.low >> 127) & (b.high >> 1)) ^
               (Word(b.low >> 127) & (a.high >> 1));
    return {lo ^ (cross << 64), hi ^ (cross >> 64) ^ tail, top};
}

static Selector moduloJ(Product value) {
    // x^130=1 modulo J. At most one cyclic fold is needed.
    Half folded = extract(value, n);
    Selector result{value.low ^ folded, Word(value.high & 3) ^ (value.top >> 2)};
    if (result.high & 2) result ^= ones;
    return result;
}

static Selector inverse(Selector a) {
    Selector b = ones, u = one, v{};
    int aDegree = degree(a), bDegree = degree(b);
    while (!zero(a)) {
        if (a == one) return (u.high & 2) ? u ^ ones : u;
        int shift = aDegree - bDegree;
        if (shift < 0) {
            std::swap(a, b);
            std::swap(u, v);
            std::swap(aDegree, bDegree);
            shift = -shift;
        }
        // Euclid coefficients have degree at most deg(J)=129.
        a ^= shiftLeft(b, shift);
        u ^= shiftLeft(v, shift);
        aDegree = degree(a);
    }
    return {};
}
static Half fold(Selector x) {
    return (x.low ^ ((x.low >> p) | (Half(x.high) << (128 - p)))) & halfMask;
}
static Selector pack(Half low, Half high) {
    return {low | (high << p), Word(high >> (128 - p))};
}
static Half rotate(Half value, int count) {
    return ((value << count) | (value >> (p - count))) & halfMask;
}
static Word reverse32(Word x) {
#if defined(__aarch64__)
    Word out;
    asm("rbit %0, %1" : "=r"(out) : "r"(x));
    return out >> 32;
#else
    Word out = 0;
    for (int i = 0; i < 32; ++i) out = (out << 1) | ((x >> i) & 1);
    return out;
#endif
}
static std::string decimal(Selector value) {
    // Convert three base-2^64 limbs by repeated exact division by ten.
    std::array<Word, 3> words{Word(value.low), Word(value.low >> 64), value.high};
    if (zero(value)) return "0";
    std::string result;
    while (words[0] || words[1] || words[2]) {
        Word carry = 0;
        for (int i = 2; i >= 0; --i) {
            Half dividend = (Half(carry) << 64) | words[i];
            words[i] = dividend / 10;
            carry = dividend % 10;
        }
        result += char('0' + carry);
    }
    return std::string(result.rbegin(), result.rend());
}

static Product defect(Selector s, Selector t) {
    auto value = multiply(s, t) ^ multiply(ones, s & t);
    value.high ^= center.high;
    return value;
}
static Half compress(Product value) {
    // The reciprocal selector defect is a multiple of K^2. Modulo K^3,
    // its low p-bit block XOR its fourth p-bit block specifies the residue.
    return (value.low ^ extract(value, 3 * p)) & halfMask;
}
static Half prefix(Half x) {
    x ^= x << 1;
    x ^= x << 2;
    x ^= x << 4;
    x ^= x << 8;
    x ^= x << 16;
    x ^= x << 32;
    x ^= x << 64;
    return x;
}

static Half compressedDefect(Selector s, Selector t) {
    // Compute only the lowest and highest 65 coefficients of each product.
    // For ST the high window starts 67 places above the upper-word product.
    Word s0 = s.low, s1 = s.low >> 64;
    Word t0 = t.low, t1 = t.low >> 64;
    Half low = multiply64(s0, t0) ^
               (Half((s0 & t1) ^ (s1 & t0)) << 64);
    Half high = (multiply64(s1, t1) >> 67) ^
        ((multiplyTop(s1, t.high) ^ multiplyTop(t1, s.high)) >> 3) ^
        (multiplyTop(s.high, t.high) << 61);
    // The product by J is a prefix XOR in the lower half. Above degree
    // n its coefficients are the parity of all remaining intersection bits.
    Selector intersection = s & t;
    Half window = (intersection.low >> p) | (Half(intersection.high) << (128 - p));
    Half lowJ = prefix(intersection.low);
    Half highJ = prefix(window);
    bool parity = __builtin_parityll(Word(window) ^ Word(window >> 64));
    if (parity) highJ ^= halfMask;
    return (low ^ high ^ lowJ ^ highJ) & halfMask;
}

struct Case {
    Selector s{}, t{}, multiplier{};
    std::array<Selector, variables> ds{}, dt{};
    bool valid = false;

    explicit Case(Word seed) {
        Half d = Half(seed) | (Half(1) << variables) |
                 (Half(reverse32(seed)) << (variables + 1));
        Half low = 1 | (Half(reverse32((~seed) ^ 1)) << (variables + 1));
        s = pack(low, low ^ d);
        Selector inv = inverse(s);
        if (zero(inv)) return;
        valid = true;
        t = {(inv.low >> 1) | (Half(inv.high & 1) << 127),
             (inv.high >> 1) | (Word(inv.low & 1) << 1)};
        if (!(t.low & 1)) t ^= ones;
        multiplier = moduloJ(multiply(inv, t));
        Half m = fold(multiplier);
        for (int i = 1; i <= variables; ++i) {
            int other = p - 1 - i;
            Half a = (Half(1) << i) | (Half(1) << other);
            Half b = rotate(m, i);
            if (other != i) b ^= rotate(m, other);
            if (b & 1) b ^= halfMask;
            ds[i - 1] = pack(a, a);
            dt[i - 1] = pack(b, b);
        }
    }
};

struct Stats {
    Word folds = 0, nonunit = 0, rejected = 0, feasible = 0;
    Word candidates = 0, exact = 0, nonexact = 0;
    std::array<Word, variables + 1> kernel{}, acceptedKernel{};
};

static void runFold(Word seed, bool emit, bool details, Stats& stats) {
    ++stats.folds;
    Case current(seed);
    if (!current.valid) {
        ++stats.nonunit;
        if (details) std::cout << "{\"type\":\"fold\",\"seed\":" << seed
                               << ",\"nonunit\":true}\n";
        return;
    }
    std::array<Half, p> pivots;
    std::array<Combination, p> combinations{};
    std::array<Combination, variables> kernel;
    int dimension = 0;
    Half rhs = compressedDefect(current.s, current.t);
    for (int i = 0; i < variables; ++i) {
        Half column = rhs ^ compressedDefect(current.s ^ current.ds[i], current.t ^ current.dt[i]);
        Combination combination = Combination(1) << i;
        while (column) {
            int pivot = degree(column);
            if (!combinations[pivot]) {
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
    Combination solution = 0;
    while (rhs) {
        int pivot = degree(rhs);
        if (!combinations[pivot]) {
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
    Selector a = current.s, b = current.t;
    for (int i = 0; i < variables; ++i) {
        if ((solution >> i) & 1) { a ^= current.ds[i]; b ^= current.dt[i]; }
    }
    std::array<Selector, variables> da{}, db{};
    for (int i = 0; i < dimension; ++i) {
        Combination chosen = kernel[i];
        while (chosen) {
            int k = __builtin_ctz(chosen);
            da[i] ^= current.ds[k];
            db[i] ^= current.dt[k];
            chosen &= chosen - 1;
        }
    }
    for (Word index = 0; index < (Word(1) << dimension); ++index) {
        if (index) { int changed = __builtin_ctzll(index); a ^= da[changed]; b ^= db[changed]; }
        ++stats.candidates;
        if (!zero(defect(a, b))) { ++stats.nonexact; continue; }
        ++stats.exact;
        if (emit) std::cout << "{\"type\":\"survivor\",\"p\":" << p
                            << ",\"seed\":" << seed << ",\"S\":\"" << decimal(a)
                            << "\",\"T\":\"" << decimal(b) << "\"}\n";
    }
}

static void selfTest() {
    Word state = 130;
    auto random = [&]() { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; };
    for (int i = 0; i < 100; ++i) {
        Word a = random(), b = random();
        if (multiply64(a, b) != portableMultiply(a, b))
            throw std::runtime_error("carryless multiplication test failed");
        Selector s{Half(random()) | (Half(random()) << 64), random() & 3};
        Selector t{Half(random()) | (Half(random()) << 64), random() & 3};
        if (compressedDefect(s, t) != compress(defect(s, t)))
            throw std::runtime_error("projected product test failed");
        Case c(random() & (seedCount - 1));
        if (!c.valid) continue;
        if (!(moduloJ(multiply(c.s, c.t)) == (ones ^ center)))
            throw std::runtime_error("inverse test failed");
        Half origin = compressedDefect(c.s, c.t), expected = origin;
        Selector u = c.s, v = c.t;
        for (int k = 0; k < variables; ++k) {
            Selector delta = moduloJ(multiply(c.ds[k], c.multiplier));
            if (delta.low & 1) delta ^= ones;
            if (!(delta == c.dt[k])) throw std::runtime_error("rotation column test failed");
            if (random() & 1) {
                u ^= c.ds[k]; v ^= c.dt[k];
                expected ^= origin ^ compressedDefect(c.s ^ c.ds[k], c.t ^ c.dt[k]);
            }
        }
        Product exact = defect(u, v);
        Half a0 = exact.low & halfMask, a1 = extract(exact, p) & halfMask;
        Half a2 = extract(exact, 2 * p) & halfMask, a3 = extract(exact, 3 * p) & halfMask;
        if ((a1 ^ a3) || (a0 ^ a2) || (a0 ^ a3) != expected)
            throw std::runtime_error("compressed affinity test failed");
    }
}

static void printDimensions(const std::array<Word, variables + 1>& hist) {
    bool comma = false;
    for (int i = 0; i <= variables; ++i) if (hist[i]) {
        if (comma) std::cout << ',';
        std::cout << '\"' << i << "\":" << hist[i]; comma = true;
    }
}

int main(int argc, char** argv) {
    if (argc < 4 || std::string(argv[1]) != "65") {
        std::cerr << "Usage: fold_product 65 start end [--emit] [--details]\n";
        return 2;
    }
    Word start = std::stoull(argv[2]), end = std::stoull(argv[3]);
    bool emit = false, details = false;
    for (int i = 4; i < argc; ++i) {
        std::string argument = argv[i];
        if (argument == "--emit") emit = true;
        else if (argument == "--details") details = true;
        else throw std::runtime_error("unknown option");
    }
    if (start > end || end > seedCount) throw std::runtime_error("invalid shard");
    selfTest();
    Stats stats;
    auto begin = std::chrono::steady_clock::now();
    for (Word seed = start; seed < end; ++seed) runFold(seed, emit, details, stats);
    double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
    std::cout << "{\"type\":\"summary\",\"p\":" << p << ",\"start\":" << start
              << ",\"end\":" << end << ",\"folds\":" << stats.folds
              << ",\"nonunit\":" << stats.nonunit << ",\"rejected\":" << stats.rejected
              << ",\"feasible_folds\":" << stats.feasible << ",\"candidates\":" << stats.candidates
              << ",\"exact_survivors\":" << stats.exact << ",\"nonexact\":" << stats.nonexact
              << ",\"seconds\":" << seconds << ",\"kernel_dimensions\":{";
    printDimensions(stats.kernel);
    std::cout << "},\"accepted_kernel_dimensions\":{";
    printDimensions(stats.acceptedKernel);
    std::cout << "}}\n";
}
