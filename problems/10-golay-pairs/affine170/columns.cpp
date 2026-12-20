// Independent column elimination, adapted from ../length146/folded73.cpp.
#include <vector>
#include <ctime>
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
constexpr Block one = 1, mask = (one << 85) - 1;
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
static Pair mul85(Block a, Block b) {
    Word x=a,y=b, ax=a>>64,by=b>>64;
    Block cross=pmul(x,by)^pmul(ax,y);
    Block low=pmul(x,y)^(cross<<64), high=pmul(ax,by)^(cross>>64);
    return {low & mask,(low>>85)^(high<<43)};
}
static Poly prod(Pair a, Pair b) {
    Pair l=mul85(a.lo,b.lo), h=mul85(a.hi,b.hi);
    Pair mid=add(add(l,h),mul85(a.lo^a.hi,b.lo^b.hi));
    return {l.lo,l.hi^mid.lo,h.lo^mid.hi,h.hi};
}
static Block cumulative(Block a) {
    for(int i=1;i<=64;i*=2) a ^= a<<i;
    return a & mask;
}
static Poly defect(Pair s, Pair t) {
    Poly r=prod(s,t);
    Block a=cumulative(s.lo & t.lo), b=cumulative(s.hi & t.hi);
    // Partial parity at bit 84 is the parity of each full 85-bit block.
    b ^= (Block(0)-(a>>84)) & mask;
    Block total=(Block(0)-(b>>84)) & mask;
    r[0]^=a; r[1]^=b^(one<<84); r[2]^=a^total; r[3]^=b^total;
    return r;
}
static Block project(Poly r) {
    // Mod (1+z^85)^3, the last block is XORed into the first three.
    // F and the modulus are divisible by J_170 of degree 169, hence the
    // remainder vanishes iff all 86 coefficients at degrees 169..254 do.
    return ((r[1]^r[3])>>84) | ((r[2]^r[3])<<1);
}
// F/K is reciprocal in padded width 3p-1. Its two cyclic p-blocks
// coincide and each first p-1 coefficients are palindromic.
static Word compress(Block projected) {
    Block high=projected>>1;
    return Word(high)&((Word(1)<<42)-1);
}
static Block rotate(Block a,int k) {return ((a<<k)&mask) | (a>>(85-k));}
static Word reflect42(Word a) {
#if defined(__aarch64__)
    Word out; asm("rbit %0,%1":"=r"(out):"r"(a)); return out>>22;
#else
    Word out=0;
    for(int i=0;i<42;++i) out=(out<<1)|((a>>i)&1);
    return out;
#endif
}
static Pair peer(Pair s,Block inv) {
    const Poly raw=prod(s,mul85(inv,inv));
    Block a=raw[0]^raw[2], b=raw[1]^raw[3];
    Pair t={(a>>1)|((b&1)<<84),(b>>1)|((a&1)<<84)};
    return t.lo&1 ? t : add(t,{mask,mask});
}
static std::string hex(Pair a) {
    const char* digits="0123456789abcdef";
    std::string out;
    do {
        out+=digits[a.lo&15];
        a.lo=(a.lo>>4)|((a.hi&15)<<81);a.hi>>=4;
    } while(a.lo || a.hi);
    std::reverse(out.begin(),out.end());
    return "0x"+out;
}
struct Counts {
    Word nonunit=0,skipped=0,rejected=0,affine=0,lifted=0,hits=0,expanded=0;
    std::array<Word,43> dims{},bad{};
};
struct Solver {
    bool emit=false,trace=false,slow=false;
    Counts c;
    std::array<Block,42> da;
    Solver(){ for(int i=1;i<=42;++i) da[i-1]=(one<<i)|(one<<(84-i)); }
    void run(Block d, Block inv) {
        const Word lowmask=(Word(1)<<42)-1;
        Word seed=Word(d)&lowmask;
        Block e=rotate(inv,84);
        Block low=1|(Block(reflect42((~Word(d)^1)&lowmask))<<43);
        Pair s0={low,low^d},t0=peer(s0,inv);
        Pair mprod=mul85(inv,e);Block multiplier=mprod.lo^mprod.hi;
        Block rhs=project(defect(s0,t0));
        if(trace && ((rhs>>85)||(rhs&1)||((rhs>>1)&lowmask)!=reflect42(Word(rhs>>43)&lowmask)))
            throw std::logic_error("base reciprocity check failed");
        std::array<Word,42> piv;
        std::array<Word,42> labels{};
        std::array<Word,42> kernel;
        std::array<Block,42> db;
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
        // S0 times each cyclic rotation of the multiplier, modulo z^170+1.
        std::array<Block,85> multHigh{};
        const Pair first=mul85(s0.lo,multiplier), second=mul85(s0.hi,multiplier);
        Pair walking={first.lo^second.hi, first.hi^second.lo};
        Block series=multiplier;
        for(int k=0;k<=84;++k) {
            multHigh[k]=walking.hi;
            Block correction=(Block(0)-(series>>84))&d;
            walking={((walking.lo<<1)&mask)^(walking.hi>>84)^correction,
                     ((walking.hi<<1)&mask)^(walking.lo>>84)^correction};
            series=rotate(series,1);
        }
        auto parity=[](Block v){return __builtin_parityll(Word(v)^Word(v>>64));};
        const Block fillHigh=cumulative(d)^((Block(0)-parity(s0.lo))&mask);
        auto shiftedHigh=[](Pair x,int k){return ((x.hi<<k)&mask)^(x.lo>>(85-k));};
        for(int i=0;i<42;++i) {
            int a=i+1,b=84-a;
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
                if(col!=compress(ordinary) || (ordinary>>85) || (ordinary&1) || ((ordinary>>1)&lowmask)!=reflect42(Word(ordinary>>43)&lowmask)) throw std::logic_error("cyclic projection disagrees");
                col=compress(ordinary);
            }
            Word comb=Word(1)<<i;
            if(reduce(col,comb,true)) kernel[dim++]=comb;
        }
        Word comb=0;
        if(!reduce(compress(rhs),comb,false)) {
            ++c.rejected;++c.bad[dim];if(trace) std::cout<<"fold "<<seed<<" inconsistent "<<dim<<'\n';return;
        }
        ++c.affine;++c.dims[dim];
        if(trace) std::cout<<"fold "<<seed<<" affine "<<dim<<'\n';
        auto changes=[&](Word z){
            Pair ret{};
            while(z) {int i=__builtin_ctzll(z);ret.lo^=da[i];ret.hi^=db[i];z&=z-1;}
            return ret;
        };
        Pair delta=changes(comb);
        std::array<Pair,42> gens;
        for(unsigned j=0;j<dim;++j) gens[j]=changes(kernel[j]);
        Word count=Word(1)<<dim;
        if(~Word(0)-c.lifted<count)throw std::overflow_error("lift counter");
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
    if(argc!=5 && argc!=6) {
        std::cerr<<"usage: columns table u begin end [--slow]\n";return 2;
    }
    std::ifstream input(argv[1]);
    int u=std::stoi(argv[2]);
    if(u!=16&&u!=13&&u!=38)return 2;
    std::vector<int> lengths=u==16?std::vector<int>{31,31,31,31,15,15,3}
                                  :std::vector<int>{509,509,7,7,3};
    std::vector<std::vector<Pair>> tables;
    Word size=1;
    for(int len:lengths){
        std::vector<Pair> row;
        size*=len;
        for(int j=0;j<len;j++){
            Word a,b,c,d;
            if(!(input>>std::hex>>a>>b>>c>>d) || a>=(1u<<21) || c>=(1u<<21))
                throw std::runtime_error("invalid CRT table");
            row.push_back({Block(a)<<64|b,Block(c)<<64|d});
        }
        tables.push_back(row);
    }
    input>>std::ws;
    if(!input.eof()) throw std::runtime_error("extra table data");
    Word begin=std::stoull(argv[3]),end=std::stoull(argv[4]);
    if(begin>=end || end>size)return 2;
    Solver s;
    s.emit=true;
    if(argc==6) {
        if(std::string(argv[5])!="--slow")return 2;
        s.slow=true;
    }
    auto b=std::clock();
    for(Word j=begin;j<end;++j) {
        Word x=j; Pair entry{mask,mask};
        for(const auto& row:tables) {
            entry=add(entry,row[x%row.size()]);
            x/=row.size();
        }
        s.run(rotate(entry.lo,42),rotate(entry.hi,43));
        if((j+1-begin)%1000000==0)
            std::cerr<<"advance "<<j+1<<" cpu "<<(std::clock()-b)/double(CLOCKS_PER_SEC)<<'\n';
    }
    auto c=s.c;
    if(c.rejected+c.affine!=end-begin) throw std::runtime_error("bad count");
    std::cout<<"total "<<begin<<' '<<end<<' '<<end-begin<<' '<<c.lifted<<' '<<c.hits<<'\n';
    std::cout<<"consistent";for(Word a:c.dims)std::cout<<' '<<a;
    std::cout<<"\ninconsistent";for(Word a:c.bad)std::cout<<' '<<a;
    std::cout<<'\n';
    std::cerr<<"elapsed cpu "<<(std::clock()-b)/double(CLOCKS_PER_SEC)<<'\n';
    std::cout.flush();
    return std::cout?0:2;
}
