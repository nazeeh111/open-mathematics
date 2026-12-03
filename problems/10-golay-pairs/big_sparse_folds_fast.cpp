// C++17. On ARM use -march=armv8-a+crypto to enable carryless multiplication.
// Usage: big_sparse_folds HALF [--audit]; one hexadecimal fold per input line.
// Each survivor is printed as fold S T in hex. Stderr gives fold status rank nullity.
// Scratch optimization for odd p <= 2047. Use big_sparse_folds.cpp beyond that bound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

using Word = std::uint64_t;
using Size = std::size_t;
constexpr Size WordBits = 64;

// A bounded inline buffer avoids heap traffic in packed elimination. Scratch
// sizing includes the largest intermediate ordinary polynomial and shift.
constexpr Size MaxHalf = 2047;
constexpr Size Capacity = (4 * MaxHalf + 255) / WordBits;

class Words {
    std::array<Word, Capacity> data;
    Size count = 0;

public:
    Words() noexcept {}
    Words(const Words& rhs) : count(rhs.count) {
        std::copy_n(rhs.data.data(), count, data.data());
    }
    Words& operator=(const Words& rhs) {
        if (&rhs != this) {
            count = rhs.count;
            std::copy_n(rhs.data.data(), count, data.data());
        }
        return *this;
    }
    Size size() const { return count; }
    bool empty() const { return count == 0; }
    Word* begin() { return data.data(); }
    const Word* begin() const { return data.data(); }
    Word* end() { return data.data() + count; }
    const Word* end() const { return data.data() + count; }
    Word& operator[](Size i) { return data[i]; }
    Word operator[](Size i) const { return data[i]; }
    Word front() const { return data[0]; }
    Word& back() { return data[count-1]; }
    Word back() const { return data[count-1]; }
    void pop_back() { --count; }
    void resize(Size n) {
        if (n > Capacity) throw std::range_error("inline polynomial capacity exceeded");
        if (n > count) std::fill(begin() + count, begin() + n, Word(0));
        count = n;
    }
    void assign(Size n, Word value) {
        if (n > Capacity) throw std::range_error("inline polynomial capacity exceeded");
        count = n;
        std::fill(begin(), end(), value);
    }
    bool operator==(const Words& rhs) const {
        return count == rhs.count && std::equal(begin(), end(), rhs.begin());
    }
};

struct Poly {
    Words words;

    bool zero() const { return words.empty(); }
    Word at(Size i) const { return i < words.size() ? words[i] : 0; }
    bool bit(Size i) const { return (at(i / WordBits) >> (i % WordBits)) & 1; }
    bool one() const { return words.size() == 1 && words.front() == 1; }

    Size size() const {
        return zero() ? 0 : (words.size() - 1) * WordBits +
            WordBits - __builtin_clzll(words.back());
    }

    void trim() {
        while (!words.empty() && words.back() == 0) words.pop_back();
    }

    void set(Size i) {
        if (words.size() <= i / WordBits) words.resize(i / WordBits + 1);
        words[i / WordBits] |= Word(1) << (i % WordBits);
    }

    void truncate(Size width) {
        const Size count = (width + WordBits - 1) / WordBits;
        if (words.size() > count) words.resize(count);
        if (count && words.size() == count && width % WordBits)
            words.back() &= (Word(1) << (width % WordBits)) - 1;
        trim();
    }

    void xorShift(const Poly& b, Size distance) {
        if (b.zero()) return;
        const Size word = distance / WordBits, shift = distance % WordBits;
        const Size needed = word + b.words.size() + (shift != 0);
        if (words.size() < needed) words.resize(needed);
        for (Size i = 0; i < b.words.size(); ++i) {
            words[word + i] ^= b.words[i] << shift;
            if (shift) words[word + i + 1] ^= b.words[i] >> (WordBits - shift);
        }
        trim();
    }

    Poly& operator^=(const Poly& b) { xorShift(b, 0); return *this; }
    bool operator==(const Poly& b) const { return words == b.words; }
    bool operator!=(const Poly& b) const { return !(*this == b); }

    std::string hex() const {
        static constexpr char digits[] = "0123456789abcdef";
        if (zero()) return "0x0";
        std::string out = "0x";
        for (Size i = (size() + 3) / 4; i-- > 0;)
            out += digits[(at(i / 16) >> ((i % 16) * 4)) & 15];
        return out;
    }
};

static Poly operator^(Poly a, const Poly& b) { return a ^= b; }

static Poly operator&(const Poly& a, const Poly& b) {
    Poly c;
    c.words.resize(std::min(a.words.size(), b.words.size()));
    for (Size i = 0; i < c.words.size(); ++i) c.words[i] = a.words[i] & b.words[i];
    c.trim();
    return c;
}

static Poly parseHex(const std::string& str) {
    Size begin = (str.size() >= 2 && str[0] == '0' && (str[1] == 'x' || str[1] == 'X')) ? 2 : 0;
    if (begin == str.size()) throw std::invalid_argument("empty hexadecimal fold");
    Poly result;
    for (Size i = str.size(); i-- > begin;) {
        const char c = str[i];
        unsigned v;
        if ('0' <= c && c <= '9') v = c - '0';
        else if ('a' <= c && c <= 'f') v = c - 'a' + 10;
        else if ('A' <= c && c <= 'F') v = c - 'A' + 10;
        else throw std::invalid_argument("invalid hexadecimal fold");
        const Size digit = str.size() - 1 - i;
        const Size word = digit / 16;
        if (v) {
            if (word >= result.words.size()) result.words.resize(word + 1);
            result.words[word] |= Word(v) << ((digit % 16) * 4);
        }
    }
    return result;
}

static Poly low(Poly a, Size n) { a.truncate(n); return a; }

static Poly right(const Poly& a, Size n) {
    const Size offset = n / WordBits, shift = n % WordBits;
    if (offset >= a.words.size()) return {};
    Poly out;
    out.words.resize(a.words.size() - offset);
    for (Size i = 0; i < out.words.size(); ++i) {
        out.words[i] = a.at(i + offset) >> shift;
        if (shift) out.words[i] |= a.at(i + offset + 1) << (WordBits - shift);
    }
    out.trim();
    return out;
}

static Poly ones(Size n) {
    Poly a;
    a.words.assign((n + WordBits - 1) / WordBits, ~Word(0));
    a.truncate(n);
    return a;
}

static Poly wrapped(const Poly& a, Size n) {
    return low(a, n) ^ right(a, n);
}

static Poly rotate(const Poly& a, Size k, Size n) {
    // Callers keep a in width n and use k < n.
    if (!k) return a;
    Poly out = right(a, n-k);
    out.xorShift(a,k);
    out.truncate(n);
    return out;
}

static void rotateOne(Poly& a, Size n) {
    Word carry = a.bit(n-1);
    const Size count = (n+WordBits-1)/WordBits;
    a.words.resize(count);
    for (Word& w : a.words) {
        const Word next = w >> 63;
        w = (w << 1) | carry;
        carry = next;
    }
    a.truncate(n);
}

static bool parity(const Poly& a) {
    Word w = 0;
    for (Word v : a.words) w ^= v;
    return __builtin_parityll(w);
}

static std::pair<Word, Word> carryless(Word a, Word b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    const auto wide = vmull_p64(a, b);
    return {Word(wide), Word(wide >> WordBits)};
#else
    Word lo = 0, hi = 0;
    while (b) {
        const unsigned shift = __builtin_ctzll(b);
        lo ^= a << shift;
        if (shift) hi ^= a >> (WordBits - shift);
        b &= b - 1;
    }
    return {lo, hi};
#endif
}

static Poly product(const Poly& a, const Poly& b) {
    if (a.zero() || b.zero()) return {};
    Poly c;
    c.words.resize(a.words.size() + b.words.size());
    for (Size i = 0; i < a.words.size(); ++i) {
        if (!a.words[i]) continue;
        for (Size j = 0; j < b.words.size(); ++j) {
            if (!b.words[j]) continue;
            const auto [lo, hi] = carryless(a.words[i], b.words[j]);
            c.words[i+j] ^= lo;
            c.words[i+j+1] ^= hi;
        }
    }
    c.trim();
    return c;
}

static Poly rem(Poly a, const Poly& m) {
    while (a.size() >= m.size()) a.xorShift(m, a.size() - m.size());
    return a;
}

static Poly inverse(Poly a, const Poly& modulus) {
    Poly b = modulus, u, v;
    u.set(0);
    while (!a.one()) {
        if (a.zero()) return {};
        if (a.size() < b.size()) { std::swap(a, b); std::swap(u, v); }
        const Size shift = a.size() - b.size();
        a.xorShift(b, shift);
        u.xorShift(v, shift);
    }
    return rem(std::move(u), modulus);
}

static Poly cumulative(Poly a, Size n) {
    a.words.resize((n + WordBits - 1) / WordBits);
    Word carry = 0;
    for (Word& w : a.words) {
        w ^= w << 1;
        w ^= w << 2;
        w ^= w << 4;
        w ^= w << 8;
        w ^= w << 16;
        w ^= w << 32;
        w ^= carry;
        carry = Word(0) - (w >> 63);
    }
    a.truncate(n);
    return a;
}

static Poly repeat(Poly a, Size p) {
    const Poly lo = a;
    a.xorShift(lo, p);
    return a;
}

static Poly defect(const Poly& s, const Poly& t, Size n) {
    Poly out = product(s, t) ^ cumulative(repeat(s & t, n), 2*n);
    Poly last;
    last.set(n-1);
    return out ^ last;
}

static bool mirror(const Poly& a, Size width, bool complement) {
    for (Size i = 0; i < (width+1)/2; ++i)
        if ((a.bit(i) ^ a.bit(width-1-i)) != complement) return false;
    return true;
}

struct Change {
    Poly s, t;
    Change& operator^=(const Change& other) {
        s ^= other.s;
        t ^= other.t;
        return *this;
    }
};

class PackedSystem {
    const Size stride;
    std::vector<Word> columns, labels;

public:
    explicit PackedSystem(Size height) :
        stride((height + WordBits - 1) / WordBits),
        columns(height * stride), labels(height * stride) {}

    void reduce(Poly& column, Poly& label) const {
        label.words.resize(stride);
        while (!column.zero()) {
            const Size bits = column.size(), base = (bits-1) * stride;
            const Size count = column.words.size();
            if (!columns[base+count-1]) break;
            for (Size w = 0; w < count; ++w)
                column.words[w] ^= columns[base+w];
            for (Size w = 0; w < stride; ++w)
                label.words[w] ^= labels[base+w];
            column.trim();
        }
        label.trim();
    }

    void insert(const Poly& column, const Poly& label) {
        const Size base = (column.size()-1) * stride;
        std::copy(column.words.begin(),column.words.end(), columns.data()+base);
        std::copy(label.words.begin(),label.words.end(), labels.data()+base);
    }
};

static Change combination(const Poly& label, const std::vector<Change>& changes) {
    Change acc;
    for (Size j = 0; j < label.words.size(); ++j) {
        Word w = label.words[j];
        while (w) {
            acc ^= changes[WordBits*j + __builtin_ctzll(w)];
            w &= w - 1;
        }
    }
    return acc;
}

// The ordinary defect is reciprocal in width 4p-1. Since it is divisible
// by 1+z^(2p), its width-(2p-1) quotient is reciprocal. Folding this
// quotient modulo 1+z^p pairs residue i with (p-2-i) mod p. Hence the
// coefficients at 0,...,(p-3)/2 and p-1 determine the folded residue.
static Poly compress(Poly residue, Size p, bool audit) {
    if (audit) {
        for (Size i = 0; i < p/2; ++i) {
            if (residue.bit(i) != residue.bit(p-2-i))
                throw std::logic_error("folded defect is not reciprocal");
        }
    }
    const bool middle = residue.bit(p-1);
    residue.truncate(p/2);
    if (middle) residue.set(p/2);
    return residue;
}

static void lifts(Size p, const Poly& d, bool audit) {
    const Size n = 2*p, m = p/2;
    if (d.size() > p || !mirror(d,p,false) || !d.bit(m))
        throw std::invalid_argument("fold must fit, be reciprocal and have its middle bit set");
    Poly k;
    k.set(0);
    k.set(p);
    const Poly inv = inverse(d, k);
    if (inv.zero()) {
        std::cerr << d.hex() << " nonunit 0 0\n";
        return;
    }

    const Poly e = rotate(inv, p-1, p);
    const Poly h = ones(p), j = ones(n);
    Poly central;
    central.set(n-1);
    const Poly mult = wrapped(product(inv, e), p);
    Poly lo;
    lo.set(0);
    for (Size i = 0; i < m; ++i)
        if (true ^ lo.bit(i) ^ d.bit(i)) lo.set(p-1-i);
    Poly s0 = lo;
    s0.xorShift(lo ^ d, p);
    Poly tInv = inverse(s0, j), shifted;
    if (tInv.zero()) throw std::logic_error("unit first fold gave nonunit first selector");
    shifted.xorShift(tInv, n-1);
    Poly t0 = rem(std::move(shifted), j);
    if (!t0.bit(0)) t0 ^= j;
    if (wrapped(t0, p) != e) throw std::logic_error("partner fold disagrees");
    const Poly raw = defect(s0, t0, n);
    if (low(raw,n) != right(raw,n)) throw std::logic_error("base defect is not periodic");
    Poly rhs = compress(raw ^ right(raw,p),p,audit);

    std::vector<Poly> multiplier(p), highPart(p);
    Poly sv = wrapped(product(s0,mult), n), mask = mult, tShift = t0;
    const Poly correction = repeat(d,p);
    for (Size i = 0; i < p; ++i) {
        multiplier[i] = mask;
        highPart[i] = right(sv,p) ^ right(tShift,p);
        rotateOne(tShift,n);
        rotateOne(sv,n);
        if (mask.bit(p-1)) sv ^= correction;
        rotateOne(mask,p);
    }
    const Poly allCorrection = right(wrapped(product(s0,h),n),p);

    PackedSystem system(m+1);
    std::vector<Poly> kernel;
    std::vector<Change> changes;
    for (Size i = 1; i <= m; ++i) {
        const Size r = p-1-i;
        Poly u;
        u.set(i);
        u.set(r);
        Poly v = multiplier[i];
        Poly high = highPart[i];
        if (r != i) {
            v ^= multiplier[r];
            high ^= highPart[r];
        }
        if (v.bit(0)) {
            v ^= h;
            high ^= allCorrection;
        }
        Poly col = high ^ rotate(v,i,p);
        if (i != r) col ^= rotate(v,r,p);
        col ^= cumulative((d&v) ^ (e&u),p);
        if (parity((lo&v) ^ (t0&u) ^ (u&v))) col ^= h;

        changes.push_back({repeat(u,p), repeat(v,p)});
        if (audit) {
            const Change& change = changes.back();
            const Poly diff = raw ^ defect(s0 ^ change.s,t0 ^ change.t,n);
            if (low(diff,n) != right(diff,n) || col != low(diff ^ right(diff,p),p))
                throw std::logic_error("cyclic column disagrees with ordinary defect");
        }

        col = compress(std::move(col),p,audit);
        Poly label;
        label.set(i-1);
        system.reduce(col,label);
        if (col.zero()) kernel.push_back(std::move(label));
        else system.insert(col,label);
    }

    Poly point;
    const Size dim = kernel.size();
    system.reduce(rhs,point);
    if (!rhs.zero()) {
        std::cerr << d.hex() << " inconsistent " << m-dim << ' ' << dim << '\n';
        return;
    }
    Change current{s0,t0};
    current ^= combination(point,changes);
    std::vector<Change> deltas;
    for (const Poly& label : kernel) deltas.push_back(combination(label,changes));

    // Binary counter supplies the changed index between successive Gray words.
    // The counter is not bounded by the machine word width.
    std::vector<bool> count(dim);
    for (;;) {
        if (defect(current.s,current.t,n).zero()) {
            if (!current.s.bit(0) || !current.t.bit(0) ||
                !mirror(current.s,n,true) || !mirror(current.t,n,true) ||
                wrapped(current.s,p) != d || wrapped(current.t,p) != e ||
                product(current.s,current.t) != (product(j,current.s & current.t) ^ central))
                throw std::logic_error("survivor failed exact selector replay");
            std::cout << d.hex() << ' ' << current.s.hex() << ' ' << current.t.hex() << '\n';
        }
        Size i = 0;
        while (i < dim && count[i]) count[i++] = false;
        if (i == dim) break;
        count[i] = true;
        current ^= deltas[i];
    }
    std::cout.flush();
    if (!std::cout) throw std::runtime_error("output write failed");
    std::cerr << d.hex() << " consistent " << m-dim << ' ' << dim << '\n';
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3 || (argc == 3 && std::string(argv[2]) != "--audit")) {
        std::cerr << "usage: big_sparse_folds HALF [--audit]\n";
        return 2;
    }
    try {
        const std::string arg = argv[1];
        if (arg.empty() || arg.find_first_not_of("0123456789") != std::string::npos)
            throw std::invalid_argument("half-length must be an odd integer >= 3");
        const auto value = std::stoull(arg);
        if (value < 3 || value % 2 == 0 || value > MaxHalf)
            throw std::invalid_argument("half-length must be odd and in [3, 2047]");
        std::ios::sync_with_stdio(false);
        std::string line;
        while (std::cin >> line) lifts(static_cast<Size>(value),parseHex(line),argc == 3);
        if (!std::cin.eof()) throw std::runtime_error("input read failed");
        if (!std::cout) throw std::runtime_error("output write failed");
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << '\n';
        return 2;
    }
}
