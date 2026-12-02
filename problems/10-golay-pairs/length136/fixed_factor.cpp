// Fixed-factor solver for length 136. C++17 with unsigned __int128.
// Usage: fixed_factor P_hex begin end [--emit] [--edge-order]
// One record per non-descending ordered (aQ,gP). No sign feasibility assumed.
#include <algorithm>
#include <array>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO) && !defined(FIXED_SOFTWARE_PRODUCT)
#include <arm_neon.h>
#define FIXED_ARM_PMULL 1
#endif

using Word = std::uint64_t;
using Short = __uint128_t;
constexpr int N = 136;
constexpr std::array<unsigned,3> atoms{3,0x139,0x1d7};

struct Wide { std::array<Word,3> w{}; };
static Wide operator^(Wide a, Wide b) { return {{a.w[0]^b.w[0],a.w[1]^b.w[1],a.w[2]^b.w[2]}}; }
static bool operator==(Wide a, Wide b) { return a.w==b.w; }
static Wide lift(Short x) { return {{Word(x),Word(x>>64),0}}; }
static void flip(Wide& a, int j) { a.w[j/64]^=Word(1)<<(j%64); }
static bool bit(Wide a,int j) { return (a.w[j/64]>>(j%64))&1; }
static Wide shift(Wide a,int k) {
    Wide r;
    for (int j=k/64;j<3;++j) {
        r.w[j]=a.w[j-k/64]<<(k%64);
        if (k%64 && j>k/64) r.w[j]|=a.w[j-k/64-1]>>(64-k%64);
    }
    return r;
}
static int deg(Word x) { return x ? 63-__builtin_clzll(x) : -1; }
static int deg(Short x) { return x>>64 ? 64+deg(Word(x>>64)) : deg(Word(x)); }
static int deg(Wide x) { return x.w[2] ? 128+deg(x.w[2]) : deg(Short(x.w[1])<<64|x.w[0]); }
static int trail(Short x) { return Word(x) ? __builtin_ctzll(Word(x)) : 64+__builtin_ctzll(Word(x>>64)); }
static Wide product(Short a,Wide b) {
    Wide r;
#ifdef FIXED_ARM_PMULL
    for (int i=0;i<2;++i) {
        Word ai=Word(a>>(64*i));
        for (int j=0;i+j<3;++j) {
            uint64x2_t v=vreinterpretq_u64_p128(vmull_p64(ai,b.w[j]));
            r.w[i+j]^=vgetq_lane_u64(v,0);
            if (i+j<2) r.w[i+j+1]^=vgetq_lane_u64(v,1);
        }
    }
#else
    while (a) { r=r^shift(b,trail(a)); a&=a-1; }
#endif
    return r;
}
constexpr Wide ones{{~Word(0),~Word(0),255}};
static Wide quotient(Short p) {
    Wide r=ones,q;
    for (int i=deg(r)-deg(p);i>=0;i=deg(r)-deg(p)) {
        flip(q,i);r=r^shift(lift(p),i);
    }
    if (deg(r)>=0) throw std::invalid_argument("P does not divide J_136");
    return q;
}
static unsigned residue(Short a,unsigned f) {
    const int d=deg(Word(f));
    for (int k=deg(a)-d;k>=0;k=deg(a)-d) a^=Short(f)<<k;
    return unsigned(a);
}
static std::string hex(Wide v) {
    std::string s;
    for (int k=4*(std::max(deg(v),0)/4); k>=0;k-=4)
        s+="0123456789abcdef"[(v.w[k/64]>>(k%64))&15];
    return s;
}
static Short parse(const std::string& s) {
    Short v=0;
    for (size_t i=s.rfind("0x",0)==0 ? 2 : 0;i<s.size();++i) {
        auto pos=std::string("0123456789abcdef").find(char(std::tolower(s[i])));
        if (pos==std::string::npos || deg(v)>63) throw std::invalid_argument("bad P");
        v=(v<<4)|pos;
    }
    return v;
}
static std::vector<Wide> regular_masks() {
    std::vector<Wide> all;
    for (int k=1;k<=N/2;++k) if (N%(2*k)==0) {
        Wide s;
        for (int i=0;i<N;++i) if ((i/k)%2==0) flip(s,i);
        all.push_back(s);all.push_back(s^ones);
    }
    return all;
}
static bool descends(Wide s,const std::vector<Wide>& regular) {
    // The first 128 positions agree with those eight places later.
    Word lo=(s.w[0]>>8)|(s.w[1]<<56), hi=(s.w[1]>>8)|(s.w[2]<<56);
    if (s.w[0]==lo && s.w[1]==hi) return true;
    for (Wide r:regular) if (s==r) return true;
    return false;
}
static Short window(Short a,int start) {
    if (start>=0) return start<128 ? a>>start : 0;
    return start> -128 ? a<<(-start) : 0;
}
template<typename T> static int parity(T x) {
    if constexpr (sizeof(T)>8) return __builtin_parityll(Word(x)^Word(x>>64));
    else return __builtin_parityll(Word(x));
}
struct Stats {
    Word enumerated=0,nonprimitive=0,firstDescent=0,noPartition=0;
    Word feasible=0,partitions=0,secondDescent=0,pending=0;
};

template<typename T>
static T equation(int k,Short a,Short ar,Wide base,int d,int e,int dim) {
    T mask=(T(1)<<dim)-1;
    T center=e%2==0 ? T(1)<<(dim-1) : 0;
    T left=T(window(ar,d+1-k)) & mask;
    T right=T(window(a,k-e+1)) & (mask^center);
    return ((left^right)<<1)|bit(base,k);
}

template<typename T>
static void solve(Short p,Short a,Wide t,Wide g0,Wide base,int d,int e,int dim,const T* cache,
                  Word seed,const std::vector<Wide>& regular,bool emit,bool edgeOrder,Stats& stats) {
    if (descends(t,regular)) {++stats.firstDescent;return;}
    const Short ar=a^p; // reversed in padded width d+1
    std::array<T,68> pivots{};  // row bit zero is its affine RHS
    for (int r=0;r<N/2;++r) {
        // Both choices list precisely the 68 indices omitted by T.
        int i=edgeOrder ? r : ((r&1) ? N/2-1-r/2 : r/2);
        int k=bit(t,i) ? N-1-i : i;
        T row=cache ? cache[k] : equation<T>(k,a,ar,base,d,e,dim);
        while (row>1) {
            int pos=deg(row)-1;
            T v=pivots[pos];
            if (!v) { pivots[pos]=row;break; }
            row^=v;
        }
        if (row==1) {++stats.noPartition;return;}
    }
    ++stats.feasible;
    auto extend = [&](T initial) {
        for (int i=0;i<dim;++i)
            if (pivots[i] && parity(pivots[i]&initial)) initial^=T(1)<<(i+1);
        return initial>>1;
    };
    auto maskDelta = [&](T core) {
        Wide g;
        while (core) {
            int i=trail(core)+1;flip(g,i);
            if (i!=e-i) flip(g,e-i);
            core&=core-1;
        }
        return product(p,g);
    };
    Wide s=product(p,g0)^maskDelta(extend(1));
    std::array<Wide,68> updates{};
    int free=0;
    for (int i=0;i<dim;++i) if (!pivots[i]) updates[free++]=maskDelta(extend(T(1)<<(i+1)));
    if (free>=63) throw std::runtime_error("partner space too large for enumeration");
    for (Word j=0;j<(Word(1)<<free);++j) {
        if (j) s=s^updates[__builtin_ctzll(j)];
        ++stats.partitions;
        if (descends(s,regular)) {++stats.secondDescent;continue;}
        ++stats.pending;
        if (emit) std::cout<<"pair "<<hex(lift(p))<<" "<<seed<<" 0x"<<hex(t)<<" 0x"<<hex(s)<<"\n";
    }
}

static void run(Short p,Word lo,Word hi,bool emit,bool edgeOrder,bool cacheRows) {
    int d=deg(p),e=N-1-d, dim=e/2, half=d/2;
    if (d<1 || d>67 || lo>hi || hi>(Word(1)<<half))
        throw std::invalid_argument("P degree or seed range out of bounds");
    Wide q=quotient(p);
    for (int i=0;i<=d;++i) if (bit(lift(p),i)!=bit(lift(p),d-i)) throw std::invalid_argument("P not reciprocal");
    if (parity(p) || parity(q.w[0]^q.w[1]^q.w[2])) throw std::invalid_argument("factors must have even weight");
    auto regular=regular_masks();
    Wide g0;flip(g0,0);
    for (int i=dim+1;i<e;++i) if (bit(q,i)) flip(g0,i);
    Short a=1|((p>>(half+1)<<(half+1))^(Short(1)<<d));
    Word gray=lo^(lo>>1);
    std::array<Short,34> changes{};
    std::array<Wide,34> deltaT{},deltaBase{};
    std::array<std::array<unsigned,3>,34> df{};
    std::array<unsigned,3> residues{};
    for (int i=0;i<half;++i) {
        changes[i]=(Short(1)<<(i+1))|(Short(1)<<(d-i-1));
        if ((gray>>i)&1) a^=changes[i];
        deltaT[i]=product(changes[i],q);
        deltaBase[i]=product(changes[i],g0);
        for (int j=0;j<3;++j) df[i][j]=residue(p,atoms[j]) ? 0 : residue(changes[i],atoms[j]);
    }
    for (int j=0;j<3;++j) residues[j]=residue(p,atoms[j]) ? 1 : residue(a,atoms[j]);
    Wide t=product(a,q),base=product(a,g0);
    std::array<Word,N> cached{};
    std::array<std::array<Word,N>,34> rowDelta{};
    cacheRows = cacheRows && dim<=63;
    if (cacheRows) {
        for (int k=0;k<N;++k) cached[k]=equation<Word>(k,a,a^p,base,d,e,dim);
        for (int j=0;j<half;++j) for (int k=0;k<N;++k)
            rowDelta[j][k]=equation<Word>(k,changes[j],changes[j],deltaBase[j],d,e,dim);
    }
    Stats stats;
    auto start=std::chrono::steady_clock::now();
    for (Word seed=lo;seed<hi;++seed) {
        if (seed!=lo) {
            int j=__builtin_ctzll(seed);
            a^=changes[j];t=t^deltaT[j];base=base^deltaBase[j];
            for (int i=0;i<3;++i) residues[i]^=df[j][i];
            if (cacheRows) for (int k=0;k<N;++k) cached[k]^=rowDelta[j][k];
        }
        ++stats.enumerated;
        if (!residues[0] || !residues[1] || !residues[2]) {++stats.nonprimitive;continue;}
        if (dim<=63) solve<Word>(p,a,t,g0,base,d,e,dim,cacheRows ? cached.data() : nullptr,seed,regular,emit,edgeOrder,stats);
        else solve<Short>(p,a,t,g0,base,d,e,dim,nullptr,seed,regular,emit,edgeOrder,stats);
    }
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout<<"summary "<<d<<" "<<hex(lift(p))<<" "<<lo<<" "<<hi<<" "<<stats.enumerated<<" "
             <<stats.nonprimitive<<" "<<stats.firstDescent<<" "<<stats.noPartition<<" "<<stats.feasible<<" "
             <<stats.partitions<<" "<<stats.secondDescent<<" "<<stats.pending<<" "<<seconds<<"\n";
}
int main(int argc,char**argv) {
    if (argc<4) throw std::invalid_argument("usage: fixed_factor P_hex begin end [--emit] [--edge-order]");
    bool emit=false,edgeOrder=false,cacheRows=false;
    for (int i=4;i<argc;++i) {
        std::string option=argv[i];
        if (option=="--emit") emit=true;
        else if (option=="--edge-order") edgeOrder=true;
        else if (option=="--cache-rows") cacheRows=true;
        else throw std::invalid_argument("unrecognized option");
    }
    run(parse(argv[1]),std::stoull(argv[2]),std::stoull(argv[3]),emit,edgeOrder,cacheRows);
}
