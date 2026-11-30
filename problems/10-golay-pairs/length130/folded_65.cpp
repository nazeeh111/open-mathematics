// Exact length-130 antipodal-fold lift. Coefficient blocks have radix z^65.
// Example: c++ -std=c++17 -O3 -march=armv8-a+crypto folded_65.cpp -o folded_65
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

using Word = std::uint64_t;
using Block = __uint128_t;
constexpr Block one = 1, mask = (one << 65) - 1;
struct Pair { Block lo, hi; };
using Poly = std::array<Block,4>;

static Pair add(Pair a, Pair b) { return {a.lo ^ b.lo, a.hi ^ b.hi}; }
static Block pmul(Word a, Word b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return vmull_p64(a,b);
#else
    Block z=0;
    while (b) { z ^= Block(a) << __builtin_ctzll(b); b &= b-1; }
    return z;
#endif
}
static Pair mul65(Block a, Block b) {
    Word x=a, y=b;
    const Block lo=pmul(x,y);
    Word ax=a>>64, by=b>>64;
    Word cross=(x & (Word(0)-by)) ^ (y & (Word(0)-ax));
    return {(lo ^ (Block(cross)<<64)) & mask,
            (lo>>65) ^ (cross>>1) ^ (Block(ax & by)<<63)};
}
static Poly prod(Pair a, Pair b) {
    Pair l=mul65(a.lo,b.lo), h=mul65(a.hi,b.hi);
    Pair mid=add(add(l,h),mul65(a.lo^a.hi,b.lo^b.hi));
    return {l.lo,l.hi^mid.lo,h.lo^mid.hi,h.hi};
}
static Block cumulative(Block a) {
    for(int i=1;i<=64;i*=2) a ^= a<<i;
    return a & mask;
}
static Poly defect(Pair s, Pair t) {
    Poly r=prod(s,t);
    Block a=cumulative(s.lo & t.lo), b=cumulative(s.hi & t.hi);
    // Partial parity at bit 64 is the parity of each full 65-bit block.
    b ^= (Block(0)-(a>>64)) & mask;
    Block total=(Block(0)-(b>>64)) & mask;
    r[0]^=a; r[1]^=b^(one<<64); r[2]^=a^total; r[3]^=b^total;
    return r;
}
static Block project(Poly r) {
    // Mod (1+z^65)^3, the last block is XORed into the first three.
    // F and the modulus are divisible by J_130 of degree 129, hence the
    // remainder vanishes iff all 66 coefficients at degrees 129..194 do.
    return ((r[1]^r[3])>>64) | ((r[2]^r[3])<<1);
}
static int degree(Block a) {
    Word hi=a>>64;
    return hi ? 127-__builtin_clzll(hi) : 63-__builtin_clzll(Word(a));
}
static Block inverse(Block d) {
    Block b=(one<<65)|1,u=1,v=0;
    int da=degree(d),db=65;
    while(d!=1) {
        if(da<db) {std::swap(da,db);std::swap(d,b);std::swap(u,v);}
        int j=da-db;
        d^=b<<j;u^=v<<j;
        if(!d) return 0;
        da=degree(d);
    }
    return u;
}
static Block rotate(Block a,int k) {return ((a<<k)&mask) | (a>>(65-k));}
static Word reflect32(Word a) {
#if defined(__aarch64__)
    Word out; asm("rbit %0,%1":"=r"(out):"r"(a)); return out>>32;
#else
    std::uint32_t out=0;
    for(int i=0;i<32;++i) out=(out<<1)|((a>>i)&1);
    return out;
#endif
}
static Block fold(Word seed) { return seed | (one<<32) | (Block(reflect32(seed))<<33); }
static Pair peer(Pair s,Block inv) {
    const Poly raw=prod(s,mul65(inv,inv));
    Block a=raw[0]^raw[2], b=raw[1]^raw[3];
    Pair t={(a>>1)|((b&1)<<64),(b>>1)|((a&1)<<64)};
    return t.lo&1 ? t : add(t,{mask,mask});
}
static std::string hex(Pair a) {
    const char* digits="0123456789abcdef";
    std::string out;
    do {
        out+=digits[a.lo&15];
        a.lo=(a.lo>>4)|((a.hi&15)<<61);a.hi>>=4;
    } while(a.lo || a.hi);
    std::reverse(out.begin(),out.end());
    return "0x"+out;
}
struct Counts {
    Word nonunit=0,skipped=0,rejected=0,affine=0,lifted=0,hits=0,expanded=0;
    std::array<Word,33> dims{};
};
struct Solver {
    bool emit=false,orbit=false,trace=false;
    Counts c;
    std::array<Block,32> da;
    Solver(){ for(int i=1;i<=32;++i) da[i-1]=(one<<i)|(one<<(64-i)); }
    void run(Word seed) {
        Block d=fold(seed),inv=inverse(d);
        if(!inv) {++c.nonunit;if(trace) std::cout<<"fold "<<seed<<" nonunit\n";return;}
        Block e=rotate(inv,64);
        if(orbit && d>e) {++c.skipped;return;}
        Block low=1|(Block(reflect32((~Word(d)^1)&0xffffffff))<<33);
        Pair s0={low,low^d},t0=peer(s0,inv);
        Pair mprod=mul65(inv,e);Block multiplier=mprod.lo^mprod.hi;
        Block rhs=project(defect(s0,t0));
        std::array<Block,66> piv;
        std::array<std::uint32_t,66> labels{};
        std::array<std::uint32_t,32> kernel;
        std::array<Block,32> db;
        unsigned dim=0;
        auto reduce=[&](Block row,std::uint32_t& comb,bool insert) {
            while(row) {
                int j=degree(row);
                if(!labels[j]) {
                    if(insert) {piv[j]=row;labels[j]=comb;}
                    return false;
                }
                row^=piv[j];comb^=labels[j];
            }
            return true;
        };
        for(int i=0;i<32;++i) {
            int a=i+1,b=64-a;
            Block delta=rotate(multiplier,a);
            if(a!=b) delta^=rotate(multiplier,b);
            if(delta&1) delta^=mask;
            db[i]=delta;
            Block col=rhs^project(defect(add(s0,{da[i],da[i]}),add(t0,{delta,delta})));
            std::uint32_t comb=std::uint32_t(1)<<i;
            if(reduce(col,comb,true)) kernel[dim++]=comb;
        }
        std::uint32_t comb=0;
        if(!reduce(rhs,comb,false)) {
            ++c.rejected;if(trace) std::cout<<"fold "<<seed<<" inconsistent "<<dim<<'\n';return;
        }
        ++c.affine;++c.dims[dim];
        if(trace) std::cout<<"fold "<<seed<<" affine "<<dim<<'\n';
        auto changes=[&](std::uint32_t z){
            Pair ret{};
            while(z) {int i=__builtin_ctz(z);ret.lo^=da[i];ret.hi^=db[i];z&=z-1;}
            return ret;
        };
        Pair delta=changes(comb);
        std::array<Pair,32> gens;
        for(unsigned j=0;j<dim;++j) gens[j]=changes(kernel[j]);
        Word count=Word(1)<<dim;
        c.lifted+=count;
        for(Word j=0;j<count;++j) {
            if(j) delta=add(delta,gens[__builtin_ctzll(j)]);
            Pair s=add(s0,{delta.lo,delta.lo}),t=add(t0,{delta.hi,delta.hi});
            Poly r=defect(s,t);
            if(trace && (r[0]!=r[3] || r[1]!=r[3] || r[2]!=r[3]))
                throw std::logic_error("truncated remainder lost a constraint");
            if(r!=Poly{}) continue;
            ++c.hits;
            if(emit) std::cout<<"solution "<<seed<<' '<<hex(s)<<' '<<hex(t)<<'\n';
            if(orbit && d!=e) {
                ++c.expanded;
                Word opposite=Word(e)&0xffffffff;
                if(fold(opposite)!=e) throw std::logic_error("peer fold mismatch");
                if(emit) std::cout<<"solution "<<opposite<<' '<<hex(t)<<' '<<hex(s)<<'\n';
            }
        }
    }
};
int main(int argc,char** argv) {
    if(argc<3) {std::cerr<<"Usage: folded_65 begin end [--orbits] [--emit] [--trace]\n";return 2;}
    Word begin=std::stoull(argv[1]),end=std::stoull(argv[2]);
    if(begin>end || end>(Word(1)<<32)) return 2;
    Solver s;
    for(int i=3;i<argc;++i) {
        std::string a=argv[i];
        if(a=="--orbits") s.orbit=true; else if(a=="--emit") s.emit=true;
        else if(a=="--trace") s.trace=true; else return 2;
    }
    for(Word j=begin;j<end;++j) s.run(j);
    auto c=s.c;
    std::cout<<"range 65 "<<begin<<' '<<end<<"\nnonunit "<<c.nonunit<<"\nskipped "<<c.skipped
             <<"\ninconsistent "<<c.rejected<<"\naffine "<<c.affine<<"\nlifted "<<c.lifted
             <<"\nhits "<<c.hits<<"\nexpanded "<<c.expanded<<'\n';
    for(int i=0;i<=32;++i) if(c.dims[i]) std::cout<<"affine_dimension "<<i<<' '<<c.dims[i]<<'\n';
}
