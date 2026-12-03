// Exhaustive four-person and deterministic eight-person checks of the local kernel.
#define CUT_CHAIN_EXCESS
#define CUT_CHAIN_FAST_INTERNAL_ROOM
#define main fastSearchMain
#include "cut-chain-fast.cpp"
#undef main
#include <random>
struct SlowRoom {
    const std::array<Move,256> &swaps;
    static void apply(State &s,const Move &m){
        Row old=s.partner;
        for(int i=0;i<m.n;++i){
            int a=m.men[i],b=m.men[(i+1)%m.n];s.partner[a]=old[b];s.seen[a]|=1<<old[b];
        }
    }
#include "cut-chain-room.hpp"
};
std::uint64_t rebuild(const State &s) {
    std::uint64_t fresh=0;
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)
        if(!(s.seen[i]&(1<<s.partner[j])))fresh|=std::uint64_t(1)<<(8*i+j);
    return fresh;
}
void test(Run &r,const State &s,int actors,int budget,int steps) {
    std::vector<unsigned short> expected;
    int canMove=r.movableBeforeCut(s,actors);
    for(int i=0;i<(int)r.moves.size();++i){
        const auto &m=r.moves[i]; if(m.n>budget)break;
        if((m.support&~actors) || !r.legal(s,m))continue;
        expected.push_back(i);State changed=s;r.apply(changed,m);
        assert(changed.fresh==rebuild(changed));
        if(canMove>=0 && (m.support&~canMove))assert(r.movableBeforeCut(changed,actors)<0);
    }
    assert(expected==r.freshCycles(s,actors,budget));
    std::vector<int> active;
    for(int i=0;i<8;++i)if(actors&(1<<i))active.push_back(i);
    auto perm=active;
    bool match=false;
    do{
        bool ok=true;
        for(size_t i=0;i<active.size();++i)if(s.seen[active[i]]&(1<<s.partner[perm[i]])){ok=false;break;}
        if(ok){match=true;break;}
    }while(std::next_permutation(perm.begin(),perm.end()));
    assert(r.internalPerfectMatching(s,actors)==match);
    std::vector<Pairs> reference;
    Pairs p{};
    auto rec=[&](auto &&self,int left,int depth)->void{
        if(!left){
            Pairs fresh=p;
            std::sort(fresh.begin(),fresh.begin()+depth);reference.push_back(fresh);return;
        }
        int low=left&-left;
        for(int bits=left^low;bits;bits&=bits-1){
            int pair=low|(bits&-bits);
            if(!r.legal(s,r.swaps[pair]))continue;
            p[depth]=pair;self(self,left^pair,depth+1);p[depth]=0;
        }
    };rec(rec,actors,0);
    assert(reference==r.freshPairings(s,actors));
    if(actors==255){
        SlowRoom slow{r.swaps};
        for(auto &pairs:reference)assert(slow.enoughReachablePairs(s,pairs,steps)==r.enoughReachablePairs(s,pairs,steps));
    }
}
int main(){
    Run r(0);std::mt19937 rng(0x51ab);
    for(int bits=0;bits<4096;++bits){
        State s{};std::iota(s.partner.begin(),s.partner.end(),0);s.seen.fill(255);
        int j=0;for(int a=0;a<4;++a)for(int b=0;b<4;++b)if(a!=b && (bits&(1<<j++)))s.seen[a]^=1<<b;
        s.fresh=rebuild(s);test(r,s,15,4,0);
    }
    for(int trial=0;trial<2048;++trial){
        State s{};std::iota(s.partner.begin(),s.partner.end(),0);std::shuffle(s.partner.begin(),s.partner.end(),rng);
        for(int i=0;i<8;++i){s.seen[i]=int(rng()&255)|(1<<s.partner[i]);s.seen[i]&=~(1<<s.partner[i^1]);}
        s.fresh=rebuild(s);test(r,s,255,2+trial%7,trial%11);
    }
    std::cout<<"local graphs checked: 4096 four-person and 2048 eight-person\n";
}
