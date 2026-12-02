// Independent two-sided coefficient tiling enumeration over F2.
// Run: two_sided P_hex begin end [--emit]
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

using Short=__uint128_t;
static Bits lift(Short a) { return {{Word(a),Word(a>>64),0}}; }
static Short parse(const std::string& text) {
    Short a=0;
    for(char c:text) {
        if(c=='x'||c=='X') { a=0;continue; }
        int v=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:c>='A'&&c<='F'?c-'A'+10:-1;
        if(v<0 || a>>(124)) throw std::invalid_argument("invalid factor");
        a=(a<<4)|v;
    }
    return a;
}
static Bits mul(Bits a,Bits b) {
    Bits out;
    for(int i=0;i<136;++i) if(bitAt(a,i)) out^=shift(b,i);
    return out;
}
static Bits divpoly(Bits a,Bits p) {
    Bits out;
    for(int i=degree(a);i>=degree(p);i=degree(a)) {
        int k=i-degree(p);out^=power(k);a^=shift(p,k);
    }
    if(a) throw std::invalid_argument("factor does not divide J");
    return out;
}
static Word rem(Bits a,Word p) {
    for(int i=degree(a);i>=degree(p);i=degree(a)) a^=shift(lift(p),i-degree(p));
    return a.w[0];
}
static int low(Bits a) {
    for(int i=0;i<3;++i) if(a.w[i]) return i*64+__builtin_ctzll(a.w[i]);
    return -1;
}
struct Counts { Word enumerated=0,nonprimitive=0,first=0,inconsistent=0,feasible=0,partitions=0,second=0,pending=0; };
struct Context { int e; Bits base, pbase, prev; std::vector<Bits> directions; };
static Context context(Bits p,Bits q) {
    int e=135-degree(p);
    Bits base=power(0);
    std::vector<Bits> directions;
    // g+g*=Q, with g0=1 and g_e=0. Every remaining pair has one free bit.
    for(int j=1;j<=e/2;++j) {
        int k=e-j;
        if(j==k) {
            if(bitAt(q,j)) throw std::logic_error("middle Q coefficient must vanish");
            directions.push_back(power(j));
        } else {
            if(bitAt(q,j)) base^=power(k);
            directions.push_back(power(j)^power(k));
        }
    }
    if(!bitAt(q,0)||!bitAt(q,e)) throw std::logic_error("Q endpoints");
    return {e,base,mul(p,base),reverse(p),directions};
}
static void solve(Bits p,Bits a,Bits q,Bits s,Word seed,bool emit,bool emitAll,const std::vector<Bits>& regs,Counts& counts,const Context& context) {
    if(descends(s,regs)) { ++counts.first;return; }
    const int d=degree(p),e=context.e,m=context.directions.size();
    const Bits base=context.base;
    const auto& directions=context.directions;
    Bits astar=p^a;
    Bits ar=reverse(a),br=ar^context.prev;
    Bits lb=mul(a,base),rb=lb^context.pbase;
    Bits variableMask;
    for(int j=0;j<m;++j)variableMask^=power(j);
    auto coefficientRow=[&](Bits poly,Bits rev,int k) {
        int amount=e-k-1;
        Bits row=shr(rev,136-k)^(amount>=0?shift(poly,amount):shr(poly,-amount));
        row=row&variableMask;
        if(e%2==0 && k>=e/2 && k-e/2<=d && bitAt(poly,k-e/2))row^=power(m-1);
        return row;
    };
    std::array<Bits,68> pivot{};std::array<bool,68> occupied{},rhs{};
    for(int offset=0;offset<68;++offset) for(int j:{offset,135-offset}) {
        bool select=bitAt(s,j);
        Bits row=coefficientRow(select?astar:a,select?br:ar,j);
        bool b=bitAt(select?rb:lb,j);
        while(row) {
            int k=low(row);
            if(!occupied[k]) { occupied[k]=true;pivot[k]=row;rhs[k]=b;break; }
            row^=pivot[k];b^=rhs[k];
        }
        if(!row&&b) { ++counts.inconsistent;return; }
    }
    ++counts.feasible;
    auto extend=[&](Bits x,bool affine) {
        for(int j=m-1;j>=0;--j) if(occupied[j]&&(dot(x,pivot[j])^(affine&&rhs[j]))) x^=power(j);
        return x;
    };
    auto materialize=[&](Bits x) { Bits g;for(int j=0;j<m;++j) if(bitAt(x,j))g^=directions[j];return g; };
    Bits g=base^materialize(extend({},true));
    std::vector<Bits> changes;
    for(int j=0;j<m;++j) if(!occupied[j])changes.push_back(mul(p,materialize(extend(power(j),false))));
    if(changes.size()>=63)throw std::runtime_error("excessive partition dimension");
    Bits t=mul(p,g);
    for(Word j=0;j<(Word(1)<<changes.size());++j) {
        if(j)t^=changes[__builtin_ctzll(j)];
        ++counts.partitions;
        if(emitAll)std::cout<<"partition "<<hex(p).substr(2)<<' '<<seed<<' '<<hex(s)<<' '<<hex(t)<<'\n';
        if(descends(t,regs)){++counts.second;continue;}
        ++counts.pending;
        if(emit)std::cout<<"pair "<<hex(p).substr(2)<<' '<<seed<<' '<<hex(s)<<' '<<hex(t)<<'\n';
    }
}
int main(int argc,char**argv) {
    if(argc<4)throw std::invalid_argument("usage: two_sided P_hex begin end [--emit]");
    Bits p=lift(parse(argv[1]));int d=degree(p);
    if(d<1||d>66||!bitAt(p,0))throw std::invalid_argument("factor degree outside1..66");
    for(int j=0;j<=d;++j) if(bitAt(p,j)!=bitAt(p,d-j)) throw std::invalid_argument("P must be reciprocal");
    if(parity(p)) throw std::invalid_argument("P must have even weight");
    Bits q=divpoly(ones,p);
    Word begin=std::stoull(argv[2]),end=std::stoull(argv[3]);
    if(begin>end||end>(Word(1)<<(d/2)))throw std::invalid_argument("bad shard");
    bool emit=false,emitAll=false;
    for(int i=4;i<argc;++i) {
        std::string option=argv[i];
        if(option=="--emit")emit=true;
        else if(option=="--emit-all")emitAll=true;
        else throw std::invalid_argument("unknown option");
    }
    Bits a=power(0);
    for(int j=d/2+1;j<d;++j)if(bitAt(p,j))a^=power(j);
    std::vector<Bits> flips,delta;
    Word gray=begin^(begin>>1);
    for(int j=1;j<=d/2;++j) {
        Bits f=j==d-j?power(j):power(j)^power(d-j);flips.push_back(f);delta.push_back(mul(f,q));
        if((gray>>(j-1))&1)a^=f;
    }
    if(!(mul(p,q)==ones))throw std::logic_error("product check");
    Bits s=mul(a,q);auto regs=regular();auto ctx=context(p,q);Counts c;auto start=std::chrono::steady_clock::now();
    std::array<Word,3> residues{};std::vector<std::array<Word,3>> changes(flips.size());
    for(int k=0;k<3;++k) {
        bool divides=!rem(p,atoms[k]);residues[k]=divides?rem(a,atoms[k]):1;
        for(int j=0;j<int(flips.size());++j)changes[j][k]=divides?rem(flips[j],atoms[k]):0;
    }
    for(Word seed=begin;seed<end;++seed) {
        if(seed!=begin){int j=__builtin_ctzll(seed);a^=flips[j];s^=delta[j];for(int k=0;k<3;++k)residues[k]^=changes[j][k];}
        ++c.enumerated;
        if(!residues[0]||!residues[1]||!residues[2]){++c.nonprimitive;continue;}
        solve(p,a,q,s,seed,emit,emitAll,regs,c,ctx);
    }
    std::cout<<"summary "<<d<<' '<<hex(p).substr(2)<<' '<<begin<<' '<<end<<' '<<c.enumerated<<' '<<c.nonprimitive<<' '<<c.first<<' '<<c.inconsistent<<' '<<c.feasible<<' '<<c.partitions<<' '<<c.second<<' '<<c.pending<<' '<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';
}
