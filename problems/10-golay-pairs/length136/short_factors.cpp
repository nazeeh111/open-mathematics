// Length-136 short reciprocal factor enumeration over F2.
// Run: short_factors min-degree max-degree [--emit] [--p HEX --begin B --end E]
// Pair records: "pair P seed S T" (masks hexadecimal; seed decimal).
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
constexpr int n = 136;
constexpr std::array<Word, 3> atoms{3, 0x139, 0x1d7};
constexpr std::array<int, 3> orders{1, 8, 8};
struct Bits {
    std::array<Word, 3> w{};
    bool operator==(const Bits& b) const { return w == b.w; }
    explicit operator bool() const { return w[0] || w[1] || w[2]; }
};
static Bits power(int i) {
    Bits b;
    b.w[i/64] = Word(1) << (i%64);
    return b;
}
static Bits operator^(Bits a, Bits b) {
    return {{a.w[0]^b.w[0], a.w[1]^b.w[1], a.w[2]^b.w[2]}};
}
static Bits& operator^=(Bits& a, Bits b) { return a = a ^ b; }
static Bits operator&(Bits a, Bits b) {
    return {{a.w[0]&b.w[0], a.w[1]&b.w[1], a.w[2]&b.w[2]}};
}
static Bits shift(Bits a, int amount) {
    Bits out;
    const int word = amount/64, offset = amount%64;
    for (int i = 0; i+word < 3; ++i) {
        out.w[i+word] ^= a.w[i] << offset;
        if (offset && i+word+1 < 3) out.w[i+word+1] ^= a.w[i] >> (64-offset);
    }
    return out;
}
static Bits shr(Bits a, int amount) {
    Bits out;
    const int word = amount/64, offset = amount%64;
    for (int i = word; i < 3; ++i) {
        out.w[i-word] ^= a.w[i] >> offset;
        if (offset && i-word > 0) out.w[i-word-1] ^= a.w[i] << (64-offset);
    }
    return out;
}
static bool bitAt(Bits a, int i) { return (a.w[i/64] >> (i%64)) & 1; }
static int degree(Word a) { return a ? 63-__builtin_clzll(a) : -1; }
static int degree(Bits a) {
    if (a.w[2]) return 128+degree(a.w[2]);
    if (a.w[1]) return 64+degree(a.w[1]);
    return degree(a.w[0]);
}
static int parity(Bits a) { return __builtin_parityll(a.w[0]^a.w[1]^a.w[2]); }
static bool dot(Bits a, Bits b) { return parity(a&b); }
static Bits multiply(Word a, Bits b) {
    Bits result;
    while (a) {
        result ^= shift(b, __builtin_ctzll(a));
        a &= a-1;
    }
    return result;
}
static Word multiply(Word a, Word b) { return multiply(a, Bits{{b,0,0}}).w[0]; }
static Bits divide(Bits value, Word p) {
    Bits quotient;
    int dp = degree(p);
    for (int dv = degree(value); dv >= dp; dv = degree(value)) {
        quotient ^= power(dv-dp);
        value ^= shift(Bits{{p,0,0}},dv-dp);
    }
    if (value) throw std::logic_error("inexact reciprocal factor");
    return quotient;
}
static Word remainder(Word x, Word divisor) {
    for (int d = degree(x); d >= degree(divisor); d = degree(x)) x ^= divisor << (d-degree(divisor));
    return x;
}
static Word reverse64(Word x) {
#if defined(__aarch64__)
    Word out;
    asm("rbit %0, %1" : "=r"(out) : "r"(x));
    return out;
#else
    Word out=0;
    for (int i=0;i<64;++i) out=(out<<1)|((x>>i)&1);
    return out;
#endif
}
static Bits reverse(Bits a) {
    return shr(Bits{{reverse64(a.w[2]),reverse64(a.w[1]),reverse64(a.w[0])}},192-n);
}
static std::string hex(Bits a) {
    const char alphabet[] = "0123456789abcdef";
    std::string out;
    for (int i = ((std::max(0,degree(a)))/4)*4; i >= 0; i -= 4)
        out += alphabet[(a.w[i/64]>>(i%64))&15];
    return "0x"+out;
}
constexpr Bits ones{{~Word(0),~Word(0),255}};
constexpr Bits repeatsMask{{~Word(0),~Word(0),0}};

static std::vector<Bits> regular() {
    std::vector<Bits> masks;
    for (int block=1; block<=n/2; ++block) {
        if (n%(2*block)) continue;
        Bits s;
        for (int i=0; i<n; ++i) if ((i/block)%2==0) s ^= power(i);
        masks.push_back(s);
        masks.push_back(s^ones);
    }
    return masks;
}
static bool descends(Bits s, const std::vector<Bits>& regs) {
    if (!((s^shr(s,8))&repeatsMask)) return true;
    for (Bits r:regs) if (s==r) return true;
    return false;
}

struct Stats {
    Word enumerated=0, nonprimitive=0, firstDescent=0, noPartition=0;
    Word feasible=0, partitions=0, secondDescent=0, pendingSigns=0;
};

static void classify(Word p, Word seed, Bits s, const std::vector<Bits>& regs,
                     bool emit, Stats& stats) {
    if (descends(s, regs)) { ++stats.firstDescent; return; }
    std::array<Bits,n> pivots;
    std::array<bool,n> occupied{}, rhs{};
    pivots[0]=power(0);
    occupied[0]=rhs[0]=true; // v(0)=1
    for (int lag=n-1; lag>=1; --lag) {
        Bits starts=s&shr(s,lag);
        Bits row=starts^shift(starts,lag);
        bool bit=parity(starts);
        while (row) {
            int d=degree(row);
            if (!occupied[d]) {
                occupied[d]=true;
                pivots[d]=row;
                rhs[d]=bit;
                break;
            }
            row^=pivots[d];
            bit^=rhs[d];
        }
        if (!row && bit) { ++stats.noPartition; return; }
    }
    ++stats.feasible;
    auto extend = [&](Bits bits, bool affine) {
        for (int i=0;i<n;++i)
            if (occupied[i] && (dot(bits,pivots[i]) ^ (affine && rhs[i]))) bits^=power(i);
        return bits;
    };
    std::array<Bits,n> generators;
    int dimension=0;
    for (int i=0;i<n;++i) if (bitAt(s,i) && !occupied[i])
        generators[dimension++]=extend(power(i),false);
    if (dimension>=64) throw std::runtime_error("partition dimension exceeds enumeration index");
    Bits v=extend({},true);
    for (Word j=0; j < (Word(1)<<dimension); ++j) {
        if (j) v^=generators[__builtin_ctzll(j)];
        Bits t=v^reverse(s^v);
        ++stats.partitions;
        if (descends(t,regs)) { ++stats.secondDescent; continue; }
        ++stats.pendingSigns;
        if (emit) std::cout << "pair " << std::hex << p << std::dec << ' ' << seed
                            << ' ' << hex(s) << ' ' << hex(t) << '\n';
    }
}

static void run(Word p, Bits q, const std::array<int,3>& multiplicities, Word begin, Word end,
                const std::vector<Bits>& regs, bool emit) {
    const int d=degree(p), variables=d/2;
    Word a=1 | ((p >> (variables+1) << (variables+1)) ^ (Word(1)<<d));
    Word gray=begin^(begin>>1);
    std::array<Word,32> flips{};
    std::array<Bits,32> delta{};
    std::array<Word,3> residues{};
    std::array<std::array<Word,3>,32> residueChanges{};
    for (int i=0;i<variables;++i) {
        flips[i]=(Word(1)<<(i+1)) | (Word(1)<<(d-i-1));
        if ((gray>>i)&1) a^=flips[i];
        delta[i]=multiply(flips[i],q);
        for (int k=0;k<3;++k) if (multiplicities[k])
            residueChanges[i][k]=remainder(flips[i],atoms[k]);
    }
    for (int k=0;k<3;++k) residues[k]=multiplicities[k] ? remainder(a,atoms[k]) : 1;
    Bits s=multiply(a,q);
    Stats stats;
    auto start=std::chrono::steady_clock::now();
    for (Word j=begin;j<end;++j) {
        if (j!=begin) {
            int i=__builtin_ctzll(j);
            s^=delta[i];
            for (int k=0;k<3;++k) residues[k]^=residueChanges[i][k];
        }
        ++stats.enumerated;
        if (!residues[0] || !residues[1] || !residues[2]) { ++stats.nonprimitive; continue; }
        classify(p,j,s,regs,emit,stats);
    }
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "summary " << d << ' ' << std::hex << p << std::dec << ' ' << begin << ' ' << end
              << ' ' << stats.enumerated << ' ' << stats.nonprimitive << ' ' << stats.firstDescent
              << ' ' << stats.noPartition << ' ' << stats.feasible << ' ' << stats.partitions
              << ' ' << stats.secondDescent << ' ' << stats.pendingSigns << ' ' << seconds
              << '\n' << std::flush;
}

int main(int argc,char** argv) {
    if (argc<3) throw std::invalid_argument("usage: short_factors min-degree max-degree [--emit] [--p HEX --begin B --end E]");
    int minD=std::stoi(argv[1]), maxD=std::stoi(argv[2]);
    Word specified=0, begin=0, end=0;
    bool emit=false, endSpecified=false;
    for (int i=3;i<argc;++i) {
        std::string arg=argv[i];
        if (arg=="--emit") emit=true;
        else if (arg=="--p" && i+1<argc) specified=std::stoull(argv[++i],nullptr,16);
        else if (arg=="--begin" && i+1<argc) begin=std::stoull(argv[++i]);
        else if (arg=="--end" && i+1<argc) { end=std::stoull(argv[++i]); endSpecified=true; }
        else throw std::invalid_argument("bad option");
    }
    if (minD<0 || minD>maxD || maxD>62 || (!specified && (begin || endSpecified)))
        throw std::invalid_argument("invalid degree interval or shard");
    auto regs=regular();
    bool found=false;
    for (int va : {1,2,4}) for (int b=0;b<=8;++b) for (int c=0;c<=8;++c) {
        int d=va+orders[1]*b+orders[2]*c;
        if (d<minD || d>maxD) continue;
        Word p=1;
        std::array<int,3> exps{va,b,c};
        for (int k=0;k<3;++k) for (int i=0;i<exps[k];++i) p=multiply(p,atoms[k]);
        if (specified && p!=specified) continue;
        found=true;
        Bits q=divide(ones,p);
        Word stop=endSpecified ? end : Word(1)<<(d/2);
        if (begin>stop || stop>(Word(1)<<(d/2))) throw std::invalid_argument("invalid seed interval");
        run(p,q,exps,begin,stop,regs,emit);
    }
    if (specified && !found) throw std::invalid_argument("factor not in degree interval");
}
