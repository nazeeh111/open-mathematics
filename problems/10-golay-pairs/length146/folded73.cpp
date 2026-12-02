// Mixed-radix CRT fold lift at length 146, adapted from length130/folded_65.cpp.
#include <fstream>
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
constexpr Block one = 1, mask = (one << 73) - 1;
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
static Pair mul73(Block a, Block b) {
    Word x=a,y=b, ax=a>>64,by=b>>64;
    Block cross=pmul(x,by)^pmul(ax,y);
    Block low=pmul(x,y)^(cross<<64), high=pmul(ax,by)^(cross>>64);
    return {low & mask,(low>>73)^(high<<55)};
}
static Poly prod(Pair a, Pair b) {
    Pair l=mul73(a.lo,b.lo), h=mul73(a.hi,b.hi);
    Pair mid=add(add(l,h),mul73(a.lo^a.hi,b.lo^b.hi));
    return {l.lo,l.hi^mid.lo,h.lo^mid.hi,h.hi};
}
static Block cumulative(Block a) {
    for(int i=1;i<=64;i*=2) a ^= a<<i;
    return a & mask;
}
static Poly defect(Pair s, Pair t) {
    Poly r=prod(s,t);
    Block a=cumulative(s.lo & t.lo), b=cumulative(s.hi & t.hi);
    // Partial parity at bit 72 is the parity of each full 73-bit block.
    b ^= (Block(0)-(a>>72)) & mask;
    Block total=(Block(0)-(b>>72)) & mask;
    r[0]^=a; r[1]^=b^(one<<72); r[2]^=a^total; r[3]^=b^total;
    return r;
}
static Block project(Poly r) {
    // Mod (1+z^73)^3, the last block is XORed into the first three.
    // F and the modulus are divisible by J_146 of degree 145, hence the
    // remainder vanishes iff all 74 coefficients at degrees 145..218 do.
    return ((r[1]^r[3])>>72) | ((r[2]^r[3])<<1);
}
// F/K is reciprocal in padded width 3p-1. Its two cyclic p-blocks
// coincide and each first p-1 coefficients are palindromic.
static Word compress(Block projected) {
    Block high=projected>>1;
    return Word(high)&((Word(1)<<36)-1);
}
static Block rotate(Block a,int k) {return ((a<<k)&mask) | (a>>(73-k));}
static Word reflect36(Word a) {
#if defined(__aarch64__)
    Word out; asm("rbit %0,%1":"=r"(out):"r"(a)); return out>>28;
#else
    Word out=0;
    for(int i=0;i<36;++i) out=(out<<1)|((a>>i)&1);
    return out;
#endif
}
static Pair peer(Pair s,Block inv) {
    const Poly raw=prod(s,mul73(inv,inv));
    Block a=raw[0]^raw[2], b=raw[1]^raw[3];
    Pair t={(a>>1)|((b&1)<<72),(b>>1)|((a&1)<<72)};
    return t.lo&1 ? t : add(t,{mask,mask});
}
static std::string hex(Pair a) {
    const char* digits="0123456789abcdef";
    std::string out;
    do {
        out+=digits[a.lo&15];
        a.lo=(a.lo>>4)|((a.hi&15)<<69);a.hi>>=4;
    } while(a.lo || a.hi);
    std::reverse(out.begin(),out.end());
    return "0x"+out;
}
struct Counts {
    Word nonunit=0,skipped=0,rejected=0,affine=0,lifted=0,hits=0,expanded=0;
    std::array<Word,37> dims{};
};
struct Solver {
    bool emit=false,trace=false,slow=false;
    Counts c;
    std::array<Block,36> da;
    Solver(){ for(int i=1;i<=36;++i) da[i-1]=(one<<i)|(one<<(72-i)); }
    void run(Block d, Block inv) {
        const Word lowmask=(Word(1)<<36)-1;
        Word seed=Word(d)&lowmask;
        Block e=rotate(inv,72);
        Block low=1|(Block(reflect36((~Word(d)^1)&lowmask))<<37);
        Pair s0={low,low^d},t0=peer(s0,inv);
        Pair mprod=mul73(inv,e);Block multiplier=mprod.lo^mprod.hi;
        Block rhs=project(defect(s0,t0));
        if(trace && ((rhs>>73)||(rhs&1)||((rhs>>1)&lowmask)!=reflect36(Word(rhs>>37)&lowmask)))
            throw std::logic_error("base reciprocity check failed");
        std::array<Word,36> piv;
        std::array<Word,36> labels{};
        std::array<Word,36> kernel;
        std::array<Block,36> db;
        unsigned dim=0;
        auto reduce=[&](Word row,Word& comb,bool insert) {
            while(row) {
                int j=63-__builtin_clzll(row);
                if(!labels[j]) {
                    if(insert) {piv[j]=row;labels[j]=comb;}
                    return false;
                }
                row^=piv[j];comb^=labels[j];
            }
            return true;
        };
        // S0 times each cyclic rotation of the multiplier, modulo z^146+1.
        std::array<Block,73> multHigh{};
        const Pair first=mul73(s0.lo,multiplier), second=mul73(s0.hi,multiplier);
        Pair walking={first.lo^second.hi, first.hi^second.lo};
        Block series=multiplier;
        for(int k=0;k<=72;++k) {
            multHigh[k]=walking.hi;
            Block correction=(Block(0)-(series>>72))&d;
            walking={((walking.lo<<1)&mask)^(walking.hi>>72)^correction,
                     ((walking.hi<<1)&mask)^(walking.lo>>72)^correction};
            series=rotate(series,1);
        }
        auto parity=[](Block v){return __builtin_parityll(Word(v)^Word(v>>64));};
        const Block fillHigh=cumulative(d)^((Block(0)-parity(s0.lo))&mask);
        auto shiftedHigh=[](Pair x,int k){return ((x.hi<<k)&mask)^(x.lo>>(73-k));};
        for(int i=0;i<36;++i) {
            int a=i+1,b=72-a;
            Block delta=rotate(multiplier,a);
            if(a!=b) delta^=rotate(multiplier,b);
            const bool fill=delta&1;
            if(fill) delta^=mask;
            db[i]=delta;
            const Block change=da[i];
            Block high=multHigh[a]^shiftedHigh(t0,a)^rotate(delta,a);
            if(a!=b) high^=multHigh[b]^shiftedHigh(t0,b)^rotate(delta,b);
            if(fill) high^=fillHigh;
            const Block cross=(d&delta)^(e&change);
            Word prefix=Word(cross);
            prefix^=prefix<<1; prefix^=prefix<<2; prefix^=prefix<<4;
            prefix^=prefix<<8; prefix^=prefix<<16; prefix^=prefix<<32;
            Word col=(Word(high)^prefix)&lowmask;
            if(parity((s0.lo&delta)^(t0.lo&change)^(change&delta))) col^=lowmask;
            if(slow||trace) {
                Block ordinary=rhs^project(defect(add(s0,{change,change}),add(t0,{delta,delta})));
                if(col!=compress(ordinary) || (ordinary>>73) || (ordinary&1) || ((ordinary>>1)&lowmask)!=reflect36(Word(ordinary>>37)&lowmask)) throw std::logic_error("cyclic projection disagrees");
                col=compress(ordinary);
            }
            Word comb=Word(1)<<i;
            if(reduce(col,comb,true)) kernel[dim++]=comb;
        }
        Word comb=0;
        if(!reduce(compress(rhs),comb,false)) {
            ++c.rejected;if(trace) std::cout<<"fold "<<seed<<" inconsistent "<<dim<<'\n';return;
        }
        ++c.affine;++c.dims[dim];
        if(trace) std::cout<<"fold "<<seed<<" affine "<<dim<<'\n';
        auto changes=[&](Word z){
            Pair ret{};
            while(z) {int i=__builtin_ctzll(z);ret.lo^=da[i];ret.hi^=db[i];z&=z-1;}
            return ret;
        };
        Pair delta=changes(comb);
        std::array<Pair,36> gens;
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
            if(d!=e) {
                ++c.expanded;
                Word opposite=Word(e)&lowmask;
                
                if(emit) std::cout<<"solution "<<opposite<<' '<<hex(t)<<' '<<hex(s)<<'\n';
            }
        }
    }
};
int main(int argc,char** argv) {
    if(argc<4) {std::cerr<<"Usage: folded73 table begin end [--emit] [--trace]\n";return 2;}
    std::ifstream input(argv[1]);
    std::array<std::array<Pair,511>,4> tables;
    for(auto& row:tables) for(auto& entry:row) {
        Word a,b,c,d;
        if(!(input>>std::hex>>a>>b>>c>>d) || a>=512 || c>=512)
            throw std::runtime_error("invalid CRT table");
        entry={Block(a)<<64|b,Block(c)<<64|d};
    }
    Word begin=std::stoull(argv[2]),end=std::stoull(argv[3]);
    if(begin>end || end>34092088321ULL) return 2;
    Solver s;
    for(int i=4;i<argc;++i) {
        std::string arg=argv[i];
        if(arg=="--slow") s.slow=true; else if(arg=="--emit") s.emit=true; else if(arg=="--trace") s.trace=true; else return 2;
    }
    for(Word j=begin;j<end;++j) {
        Word x=j; Pair entry{mask,mask};
        for(const auto& row:tables) {
            Word u=x+255; x=u/511;
            entry=add(entry,row[(u%511+256)%511]);
        }
        s.run(entry.lo,entry.hi);
    }
    auto c=s.c;
    std::cout<<"range "<<begin<<' '<<end<<"\ninconsistent "<<c.rejected<<"\naffine "<<c.affine
             <<"\nlifted "<<c.lifted<<"\nhits "<<c.hits<<"\nexpanded "<<c.expanded<<'\n';
    for(int i=0;i<=36;++i) if(c.dims[i]) std::cout<<"dimension "<<i<<' '<<c.dims[i]<<'\n';
}
