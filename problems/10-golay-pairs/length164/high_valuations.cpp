// Read an affine basis of 82-bit halves from stdin. Index pairs are mirror pairs.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using Block = __uint128_t;
using Word = std::uint64_t;
constexpr Block one = 1, all = (one<<82)-1;

static Word reverse64(Word x) {
#if defined(__clang__)
    return __builtin_bitreverse64(x);
#else
    Word y=0;
    for (int i=0;i<64;++i) {y=(y<<1)|(x&1); x>>=1;}
    return y;
#endif
}
static Block reflect(Block x) {
    return (Block(reverse64(Word(x)))<<18) | (reverse64(Word(x>>64))>>46);
}
static int highest(Block x) {
    Word h=Word(x>>64);
    return h ? 127-__builtin_clzll(h) : 63-__builtin_clzll(Word(x));
}
static bool parity(Block x) {return __builtin_parityll(Word(x)^Word(x>>64));}
static Block from_hex(const std::string& s) {
    Block x=0;
    for(char c:s) {if (!((c>='0'&&c<='9')||(c>='a'&&c<='f'))) throw std::invalid_argument("hex");
        x=(x<<4)|(c<='9'?c-'0':c-'a'+10);}
    return x;
}
struct System {
    std::array<Block,82> pivots{};
    int rank=0;
    bool insert(Block incidence,bool rhs) {
        // The variable associated to site's zero mirror pair is fixed to zero.
        Block row=(incidence&~one)|Block(rhs);
        while(row>1) {
            int j=highest(row);
            if(!pivots[j]) {pivots[j]=row;++rank;return true;}
            row^=pivots[j];
        }
        return row==0;
    }
};
static int scan(Block lo,Block hi,bool repeating) {
    System system;
    for(int k=1;k<=81;++k) {
        const int d=82-k;
        // At physical lag 164-k only the low-to-high edges at displacement d occur.
        Block far=lo&(hi>>d);
        if(!system.insert(far^reflect(far<<d),parity(far)))return -1;
        Block left=lo&(lo>>k),right=hi&(hi>>k),cross=hi&(lo>>d);
        Block inc_l=left^(left<<k)^(cross<<d);
        Block inc_h=right^(right<<k)^cross;
        if(!system.insert(inc_l^reflect(inc_h),parity(left^right^cross)))return -1;
        // A repeating mask always has the upper-half partition as a solution.
        if(repeating && system.rank==81)return 0;
    }
    Block middle=lo&hi;
    if(!system.insert(middle^reflect(middle),parity(middle)))return -1;
    return 81-system.rank;
}
int main(int argc,char** argv) {
    if(argc!=4)return 2;
    int e=std::stoi(argv[1]);unsigned start=std::stoul(argv[2]),end=std::stoul(argv[3]);
    if((e!=1&&e!=2)||start>end||end>(1u<<20))return 2;
    std::string word;
    if(!(std::cin>>word))return 2;
    Block half=from_hex(word);std::array<Block,20> delta;
    for(Block& v:delta){if(!(std::cin>>word))return 2;v=from_hex(word);}
    unsigned gray=start^(start>>1);
    for(int j=0;j<20;++j)if(gray&(1u<<j))half^=delta[j];
    unsigned inconsistent=0,unique=0,emit=0;
    for(unsigned i=start;i<end;++i) {
        if(i!=start)half^=delta[__builtin_ctz(i)];
        int dim=scan(half,e==1?all^half:half,e==2);
        if(dim<0){++inconsistent;continue;}
        if(dim==0)++unique;
        if(e==2&&dim==0)continue;
        ++emit;
        std::cout<<i<<' '<<std::hex<<Word(half>>64)<<' '<<Word(half)<<std::dec<<' '<<dim<<'\n';
    }
    std::cerr<<start<<' '<<end<<' '<<inconsistent<<' '<<unique<<' '<<emit<<'\n';
}
