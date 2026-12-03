// Sparse input variant of length146/folded73.cpp. Read full folds as hex masks.
// Compile with -O3 -std=c++17 -DHALF_LENGTH=89. Output: fold S T (hex).
// With --orbits, each input line is a center (0 or 1) and a dephased
// root in hex. Center 0 contributes just that root, center 1 its unit orbit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#include <stdexcept>
#include <string>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif
#ifndef HALF_LENGTH
#define HALF_LENGTH 89
#endif
using Word = std::uint64_t;
using Block = __uint128_t;
constexpr int p = HALF_LENGTH, m = (p-1)/2;
static_assert(p >= 3 && p <= 125 && p % 2);
constexpr Block one=1, mask=(one<<p)-1;
struct Pair {Block lo,hi;};
using Poly=std::array<Block,4>;

static Pair add(Pair a,Pair b) {return {a.lo^b.lo,a.hi^b.hi};}
static Block carryless(Word a,Word b) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    return vmull_p64(a,b);
#else
    Block x=0;
    while (b) {x^=Block(a)<<__builtin_ctzll(b);b&=b-1;}
    return x;
#endif
}
static Pair multiply(Block a,Block b) {
    Word al=Word(a),bl=Word(b),ah=Word(a>>64),bh=Word(b>>64);
    Block cross=carryless(al,bh)^carryless(ah,bl);
    Block low=carryless(al,bl)^(cross<<64), high=carryless(ah,bh)^(cross>>64);
    return {low&mask, (low>>p)^(high<<(128-p))};
}
static Poly product(Pair s,Pair t) {
    Pair lo=multiply(s.lo,t.lo),hi=multiply(s.hi,t.hi);
    Pair mid=add(add(lo,hi),multiply(s.lo^s.hi,t.lo^t.hi));
    return {lo.lo,lo.hi^mid.lo,mid.hi^hi.lo,hi.hi};
}
static Block rotate(Block x,int k){return ((x<<k)&mask)|(x>>(p-k));}
static int degree(Block x){
    return x>>64 ? 127-__builtin_clzll(Word(x>>64)):63-__builtin_clzll(Word(x));
}
// Extended polynomial Euclidean algorithm. Bezout coefficients are reduced cyclically.
static Block inverse(Block d){
    Block u=d,v=one|(one<<p),a=1,b=0;
    while(u!=1) {
        if(!u)return 0;
        int k=degree(u)-degree(v);
        if(k<0){std::swap(u,v);std::swap(a,b);k=-k;}
        u^=v<<k;a^=rotate(b,k%p);
    }
    return a;
}
static Block cumulative(Block a) {
    for(int shift=1;shift<p;shift*=2)a^=a<<shift;
    return a&mask;
}
static Poly defect(Pair s,Pair t){
    Poly r=product(s,t);
    Block a=cumulative(s.lo&t.lo);
    Block b=cumulative(s.hi&t.hi)^((Block(0)-(a>>(p-1)))&mask);
    Block total=(Block(0)-(b>>(p-1)))&mask;
    r[0]^=a;r[1]^=b^(one<<(p-1));r[2]^=a^total;r[3]^=b^total;
    return r;
}
static Block project(const Poly& r){
    // Modulo K^3 fold block 3 into blocks 0..2. The remainder is divisible
    // by J_(2p) of degree 2p-1; its high p+1 bits therefore suffice.
    return ((r[1]^r[3])>>(p-1))|((r[2]^r[3])<<1);
}
static Pair partner(Pair s,Block inv){
    Poly raw=product(s,multiply(inv,inv));
    Block a=raw[0]^raw[2],b=raw[1]^raw[3];
    Pair t={(a>>1)|((b&1)<<(p-1)),(b>>1)|((a&1)<<(p-1))};
    return (t.lo&1)?t:add(t,{mask,mask});
}
static std::string hex(Pair x){
    std::string result;
    do{
        unsigned digit=0;
        for(int k=0;k<4;++k){
            digit|=unsigned(x.lo&1)<<k;
            x.lo=(x.lo>>1)|((x.hi&1)<<(p-1));x.hi>>=1;
        }
        result.push_back("0123456789abcdef"[digit]);
    }while(x.lo||x.hi);
    std::reverse(result.begin(),result.end());
    return "0x"+result;
}
static Block parse(const std::string& token){
    size_t i=token.compare(0,2,"0x")==0?2:0;
    if(i==token.size())throw std::runtime_error("empty fold");
    Block x=0;
    for(;i<token.size();++i){
        char c=token[i];
        int v=c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:c>='A'&&c<='F'?c-'A'+10:-1;
        if(v<0 || x>(mask>>4))throw std::runtime_error("invalid or oversized fold");
        x=(x<<4)|unsigned(v);
    }
    if(x>mask)throw std::runtime_error("oversized fold");
    return x;
}
struct Solver{
    Word read=0,nonunit=0,inconsistent=0,lifts=0,hits=0;
    void run(Block d){
        ++read;
        if(!((d>>m)&1))throw std::runtime_error("missing middle bit");
        Block low=1;
        for(int i=0;i<m;++i){
            if(((d>>i)^(d>>(p-1-i)))&1)throw std::runtime_error("nonpalindromic fold");
            if((1^(low>>i)^(d>>i))&1)low|=one<<(p-1-i);
        }
        Block inv=inverse(d);
        if(!inv){++nonunit;return;}
        Pair s={low,low^d},t=partner(s,inv);
        Block rhs=project(defect(s,t));
        Pair coeff=multiply(inv,rotate(inv,p-1));
        Block multiplier=coeff.lo^coeff.hi;
        std::array<Block,p+1> piv{};
        std::array<Word,p+1> labels{};
        std::array<Word,m> kernel{};
        std::array<Pair,m> changes{};
        int dim=0;
        auto reduce=[&](Block value,Word& label,bool insert){
            while(value){
                int top=degree(value);
                if(!piv[top]){
                    if(insert){piv[top]=value;labels[top]=label;}
                    return false;
                }
                value^=piv[top];label^=labels[top];
            }
            return true;
        };
        for(int j=0;j<m;++j){
            int a=j+1,b=p-1-a;
            Block ds=(one<<a)|(one<<b);
            Block dt=rotate(multiplier,a);
            if(a!=b)dt^=rotate(multiplier,b);
            if(dt&1)dt^=mask;
            changes[j]={ds,dt};
            Block col=project(defect(add(s,{ds,ds}),add(t,{dt,dt})))^rhs;
            Word label=Word(1)<<j;
            if(reduce(col,label,true))kernel[dim++]=label;
        }
        Word at=0;
        if(!reduce(rhs,at,false)){++inconsistent;return;}
        auto shift=[&](Word v){
            Pair x{};
            while(v){x=add(x,changes[__builtin_ctzll(v)]);v&=v-1;}
            return x;
        };
        Pair delta=shift(at);
        std::array<Pair,m> gens;
        for(int j=0;j<dim;++j)gens[j]=shift(kernel[j]);
        Word total=Word(1)<<dim;
        lifts+=total;
        for(Word i=0;i<total;++i){
            if(i)delta=add(delta,gens[__builtin_ctzll(i)]);
            Pair ss=add(s,{delta.lo,delta.lo}),tt=add(t,{delta.hi,delta.hi});
            if(defect(ss,tt)==Poly{}){
                ++hits;std::cout<<hex({d,0})<<' '<<hex(ss)<<' '<<hex(tt)<<'\n';
            }
        }
    }
};
// Byte lookup tables implement the action j -> h*j modulo p. For symmetric
// roots, h and -h act identically. This also works for odd composite p.
class Orbits {
    using ByteImages = std::array<std::array<Block,256>,(p+7)/8>;
    std::vector<ByteImages> tables;
    std::set<Block> expanded, direct;
    Solver& solver;

    std::vector<Block> images(Block x) const {
        std::vector<Block> orbit;
        orbit.reserve(tables.size());
        for(const auto& table:tables) {
            Block image=0,input=x;
            for(const auto& byte:table) {
                image|=byte[unsigned(input&255)];input>>=8;
            }
            orbit.push_back(image);
        }
        std::sort(orbit.begin(),orbit.end());
        orbit.erase(std::unique(orbit.begin(),orbit.end()),orbit.end());
        return orbit;
    }
public:
    explicit Orbits(Solver& s):solver(s) {
        for(int h=1;h<=m;++h) if(std::gcd(h,p)==1) {
            tables.emplace_back();
            auto& table=tables.back();
            for(unsigned k=0;k<table.size();++k){
                table[k][0]=0;
                for(unsigned v=1;v<256;++v) {
                    unsigned j=k*8+__builtin_ctz(v);
                    table[k][v]=table[k][v&(v-1)]|(one<<(h*j%p));
                }
            }
        }
    }
    void collect(int center,Block x) {
        if(!(x&1))throw std::runtime_error("missing dephased constant bit");
        for(int j=1;j<=m;++j)
            if(((x>>j)^(x>>(p-j)))&1)throw std::runtime_error("asymmetric dephased root");
        if(center==0){direct.insert(x);return;}
        if(center!=1)throw std::runtime_error("center must be 0 or 1");
        auto orbit=images(x);
        if(expanded.insert(orbit.front()).second)
            for(Block v:orbit)solver.run(rotate(v,m));
    }
    void finish() {
        Word overlap=0;
        for(Block x:direct) {
            if(expanded.count(images(x).front()))++overlap;
            else solver.run(rotate(x,m));
        }
        std::cerr<<"center0_roots "<<direct.size()<<" center1_orbits "<<expanded.size()
                 <<" center0_overlap "<<overlap<<"\n";
    }
};

int main(int argc,char** argv){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    Solver s;
    std::string token;
    if(argc==2 && std::string(argv[1])=="--orbits"){
        Orbits orbits(s);
        while(std::cin>>token){
            if(token!="0" && token!="1")throw std::runtime_error("invalid center");
            int center=token[0]-'0';
            if(!(std::cin>>token))throw std::runtime_error("missing root");
            orbits.collect(center,parse(token));
        }
        orbits.finish();
    }else if(argc==1){
        while(std::cin>>token)s.run(parse(token));
    }else{std::cerr<<"usage: sparse_folds [--orbits]\n";return 2;}
    if(!std::cin.eof())throw std::runtime_error("input read failure");
    std::cerr<<"folds "<<s.read<<" nonunit "<<s.nonunit<<" inconsistent "<<s.inconsistent
             <<" cubic_lifts "<<s.lifts<<" solutions "<<s.hits<<"\n";
}
