// Enumerate a specified number of advances between full swap cuts at order eight.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <vector>
#include <tuple>
#include <string>
#include <sstream>
#include <stdexcept>
// The original ten-step replay remains the default. Shorter chains allow
// more cost in the two exterior intervals and between successive full cuts.
#ifndef CUT_CHAIN_RANK
#define CUT_CHAIN_RANK 10
#endif
constexpr int chainRank = CUT_CHAIN_RANK;
static_assert(chainRank >= 1 && chainRank <= 10);
constexpr int slackBudget = 48 - 4 * chainRank;
constexpr int maxInnerMoves = slackBudget / 2;
using Row=std::array<int,8>;
using Pairs=std::array<int,4>;
using Word=std::array<int,28>;
using Counts=std::array<int,256>;
struct Move {int support,n;std::array<int,8> men;int code;};
// Byte i lists current owners whose partners are still fresh for man i.
constexpr std::uint64_t byteOnes=0x0101010101010101ULL;
constexpr std::uint64_t diagonal=0x8040201008040201ULL;
struct State {Row partner,seen;std::uint64_t fresh=~diagonal;};
struct Key {
    int support, parts, n;std::array<int,maxInnerMoves> inner;Pairs pairs;
    bool operator<(const Key &b)const{return std::tie(support,parts,n,inner,pairs)<std::tie(b.support,b.parts,b.n,b.inner,b.pairs);}
};
struct Run {
    std::vector<Move> moves;
    std::array<Move,256> swaps;
    struct CycleNode {std::array<int,8> child{};int move=-1;};
    std::vector<CycleNode> trie;
    std::array<std::vector<unsigned short>,29> cycleBuffer;
    std::array<std::vector<Pairs>,29> pairingBuffer;
    std::vector<Row> group;
    std::array<int,11> blocks{};
    Word recordWord{};std::array<int,28> recordCodes{};
    std::array<Move,28> word{};
    std::array<Counts,29> countPrefix{};
    Word supportPrefix{};
    int cachedLength=0;
    int length=0,recordLength=0,best=0,minTail=0,headType=0;
    long long cap,nodes=0,finished=0,scored=0;
    std::array<long long,12> levels{};
    std::map<int,long long> histogram; std::ofstream archive; bool commute=true;
    static int image(int x,const Row &p){
        int out=0;while(x){int i=__builtin_ctz((unsigned)x);x&=x-1;out|=1<<p[i];}return out;
    }
    static int cycleCode(std::array<int,8> a,int n){
        int at=0;for(int i=1;i<n;++i)if(a[i]<a[at])at=i;
        int q=n;for(int i=0;i<n;++i)q=8*q+a[(at+i)%n];return q;
    }
    Run(long long budget):cap(budget){
        countPrefix[0].fill(1);
        Row id{0,1,2,3,4,5,6,7},p=id;
        do{
            bool valid=true;for(int i=0;i<8;++i)valid &= p[i^1]==(p[i]^1);
            if(valid)group.push_back(p);
        }while(std::next_permutation(p.begin(),p.end()));
        for(int x=1;x<256;++x){
            int n=__builtin_popcount((unsigned)x);
            if(n<2 || n>8)continue;
            std::array<int,8>a{};int j=0;
            for(int i=0;i<8;++i)if(x&(1<<i))a[j++]=i;
            do{
                Move m{x,n,a,cycleCode(a,n)};if(n==2)swaps[x]=m;
                moves.push_back(m);
            }while(std::next_permutation(a.begin()+1,a.begin()+n));
        }
        std::stable_sort(moves.begin(),moves.end(),[](const Move &a,const Move &b){return a.n<b.n;});
        // IDs in moves already have the reference traversal order.
        assert(moves.size()<65536);
        trie.resize(8);
        for(int i=0;i<(int)moves.size();++i){
            const Move &m=moves[i];
            int node=m.men[0];
            for(int j=1;j<m.n;++j){
                const int v=m.men[j];
                int next=trie[node].child[v];
                if(!next){
                    next=trie.size();trie[node].child[v]=next;trie.emplace_back();
                }
                node=next;
            }
            trie[node].move=i;
        }
    }
    static bool legal(const State &s,const Move &m){
        for(int k=0;k<m.n;++k)if(s.seen[m.men[k]]&(1<<s.partner[m.men[(k+1)%m.n]]))return false;
        return true;
    }
    const std::vector<unsigned short>& freshCycles(const State &s,int men,int budget) {
        auto &out=cycleBuffer[length];out.clear();
        auto extend=[&](auto &&self,int root,int last,int remaining,int node,int n)->void {
            unsigned choices=static_cast<unsigned>(s.fresh>>(8*last))&255U;
            if(n>=2 && (choices&(1U<<root)))out.push_back(trie[node].move);
            if(n==budget)return;
            for(choices&=remaining;choices;choices&=choices-1){
                int v=__builtin_ctz(choices);
                self(self,root,v,remaining^(1<<v),trie[node].child[v],n+1);
            }
        };
        for(int roots=men;roots;roots&=roots-1){
            int root=__builtin_ctz(static_cast<unsigned>(roots));
            extend(extend,root,root,men&~((2<<root)-1),root,1);
        }
        std::sort(out.begin(),out.end());
        return out;
    }
    const std::vector<Pairs>& freshPairings(const State &s,int men) {
        auto &out=pairingBuffer[length];out.clear();
        Pairs pairs{};
        auto fill=[&](auto &&self,int left,int n)->void{
            if(!left){
                Pairs sorted=pairs;std::sort(sorted.begin(),sorted.begin()+n);
                out.push_back(sorted);return;
            }
            int i=__builtin_ctz(static_cast<unsigned>(left)),a=1<<i;
            int partners=static_cast<int>((s.fresh>>(8*i))&255U)&(left^a);
            for(;partners;partners&=partners-1){
                int j=__builtin_ctz(static_cast<unsigned>(partners));
                if(!((s.fresh>>(8*j+i))&1))continue;
                int pair=a|(1<<j);pairs[n]=pair;
                self(self,left^pair,n+1);pairs[n]=0;
            }
        };
        fill(fill,men,0);return out;
    }
    // Return -1 if the changed women/men cannot all make a final fresh swap.
    // A participant with just one remaining partner must reserve it for the end.
    static int movableBeforeCut(const State &s,int changed) {
        unsigned seen=0,multiple=0,rows=0;
        for(unsigned bits=changed;bits;bits&=bits-1){
            int i=__builtin_ctz(bits);
            unsigned row=static_cast<unsigned>(s.fresh>>(8*i)) & changed;
            if(row==0)return -1;
            if(row&(row-1))rows|=1U<<i;
            multiple|=seen&row;seen|=row;
        }
        if(seen!=static_cast<unsigned>(changed))return -1;
        return rows&multiple;
    }
    static void apply(State &s,const Move &m){
        const auto old=s.fresh;
        auto moved=old & ~(byteOnes*static_cast<unsigned>(m.support));
        for(int k=0;k<m.n;++k){
            int i=m.men[k],j=m.men[(k+1)%m.n];
            moved|=((old>>j)&byteOnes)<<i;
        }
        s.fresh=moved&~diagonal;
        int first=s.partner[m.men[0]];
        for(int k=0;k<m.n;++k){
            int i=m.men[k];int w=k+1<m.n?s.partner[m.men[k+1]]:first;
            s.partner[i]=w;s.seen[i]|=1<<w;
        }
    }
    bool orbit(const Key &key,const std::array<Move,maxInnerMoves> &inner,const std::vector<int> &sym,std::vector<int> &keep)const{
        if(sym.size()<=1){keep=sym;return true;}
        for(int g:sym){
            const Row &p=group[g];
            Key moved=key;moved.support=image(key.support,p);
            if(moved.support<key.support)return false;
            if(moved.support!=key.support)continue;
            for(int i=0;i<key.n;++i){
                auto m=inner[i];for(int j=0;j<m.n;++j)m.men[j]=p[m.men[j]];
                moved.inner[i]=cycleCode(m.men,m.n);
            }
            for(int i=0;i<key.parts;++i)moved.pairs[i]=image(key.pairs[i],p);
            std::sort(moved.pairs.begin(),moved.pairs.begin()+key.parts);
            if(moved<key)return false;
            if(!(key<moved))keep.push_back(g);
        }
        return true;
    }
#ifdef CUT_CHAIN_COVERS
#include "cut-chain-cover.hpp"
#endif
#ifdef CUT_CHAIN_EXACT
    int exactBest = -1;
    std::vector<int> exactWord;
#include "cut-chain-rank.hpp"
#endif
#ifdef CUT_CHAIN_SIDE_CAP
#include "cut-chain-fast-side.hpp"
#endif
    const Counts &prefixCounts(){
        // Reuse exact ideals on the common prefix of consecutive scored words.
        int j=0;
        while(j<length && j<cachedLength && supportPrefix[j]==word[j].support)++j;
        for(;j<length;++j){
            int x=word[j].support;supportPrefix[j]=x;
#ifdef CUT_CHAIN_SIDE_CAP
            headCost[j+1]=headCost[j]+word[j].n;
#endif
            const auto &prev=countPrefix[j];auto &next=countPrefix[j+1];
            for(int s=0;s<256;++s)next[s]=prev[s&~x]+((s&x)==x?prev[s]:0);
        }
        cachedLength=length;
        return countPrefix[length];
    }
    void score(){
        const auto &b=prefixCounts();
#ifdef CUT_CHAIN_EXACT
        if (b.back() > exactBest && actualRank() == chainRank) {
            exactBest = b.back();
            exactWord.clear();
            for (int j=0; j<length; ++j) exactWord.push_back(word[j].code);
        }
#endif
        ++scored;++histogram[b.back()];
        if(archive.is_open()){archive<<b.back();for(int k=0;k<length;++k)archive<<" "<<word[k].code;archive<<'\n';}
        if(b.back()>best){
            best=b.back();recordLength=length;
            for(int k=0;k<length;++k){recordWord[k]=word[k].support;recordCodes[k]=word[k].code;}
        }
    }
#ifdef MARKED_LIMIT
#include "marked-side.hpp"
#endif
    void tail(const State &s,int remaining,int used){
#ifdef CUT_CHAIN_SATURATION
        if(!canSaturate(s.fresh)) return;
        if(used>=minTail && !s.fresh) score();
#else
        if(used>=minTail)score();
#endif
        if(remaining<2)return;
        for(int id:freshCycles(s,255,remaining)){
            const Move &m=moves[id];
            State next=s;apply(next,m);word[length++]=m;tail(next,remaining-m.n,used+m.n);--length;
        }
    }
#if defined(CUT_CHAIN_FAST_INTERNAL_ROOM) || defined(CUT_CHAIN_SATURATION)
#include "cut-chain-fast-inner.hpp"
#endif
#if defined(CUT_CHAIN_EXCESS) || defined(CUT_CHAIN_SATURATION)
#include "cut-chain-fast-room.hpp"
#endif
#ifdef CUT_CHAIN_SATURATION
#include "cut-chain-saturation.hpp"
#endif
#ifdef CUT_CHAIN_SHARD_DEPTH
#include "cut-chain-shard.hpp"
#endif
    void advance(const State &s,const Pairs &pending,int depth,int slack,const std::vector<int> &sym){
#ifdef CUT_CHAIN_SHARD_DEPTH
        if (depth==CUT_CHAIN_SHARD_DEPTH && !inShard(pending)) return;
#endif
#ifndef CUT_CHAIN_FAST_LIVE_BUDGET
        if(++nodes>cap)return;
        ++levels[depth];
#endif
#if defined(CUT_CHAIN_EXCESS) || defined(CUT_CHAIN_SATURATION)
        if (!enoughReachablePairs(s, pending, chainRank-depth)) return;
#endif
        if constexpr (chainRank < 10) {
            // Reserve the terminal swap. A man can advance at most once per cut step.
            const int stepsLeft = chainRank - depth;
            int totalRoom = 0;
            for (int man = 0; man < 8; ++man)
                totalRoom += std::min(stepsLeft, 7 - __builtin_popcount((unsigned)s.seen[man]));
            if (totalRoom < 4 * stepsLeft) return;
        }
#ifdef CUT_CHAIN_FAST_LIVE_BUDGET
        if(++nodes>cap)return;
        ++levels[depth];
#endif
#ifdef CUT_CHAIN_SIDE_CAP
        if(sideRulesOutExcess(pending,chainRank-depth))return;
#endif
        if(depth==chainRank){
            ++finished;State end=s;
            for(int x:pending){assert(legal(end,swaps[x]));apply(end,swaps[x]);word[length++]=swaps[x];}
#ifdef MARKED_LIMIT
            markedTail(end,slack,length);
#else
            tail(end,slack,0);
#endif
            length-=4;return;
        }
        for(int subset=0;subset<16;++subset){
            int r=__builtin_popcount((unsigned)subset);
            if(r<2 || 2*r-4+minTail>slack)continue;
            int changed=0;for(int i=0;i<4;++i)if(subset&(1<<i))changed|=pending[i];
            bool least=true;
            for(int k=depth-1;commute && k>=0 && !(changed&blocks[k]);--k)if(blocks[k]>changed){least=false;break;}
            if(!least)continue;
            State moved=s;int base=length;
            for(int i=0;i<4;++i)if(subset&(1<<i)){
                auto m=swaps[pending[i]];apply(moved,m);word[length++]=m;
            }
            int spare=slack-(2*r-4);
            std::array<Move,maxInnerMoves> inside{};
            auto internal=[&](auto &&self,const State &cur,int extra,int k)->void{
#ifdef CUT_CHAIN_FAST_INTERNAL_ROOM
                if(!internalParticipationRoom(cur,chainRank-depth-1))return;
#endif
                int movable=movableBeforeCut(cur,changed);
                if(movable<0)return;
#if defined(CUT_CHAIN_FAST_INTERNAL_ROOM) && !defined(CUT_CHAIN_FAST_NO_HALL)
                if(!internalPerfectMatching(cur,changed))return;
#endif
                for(const auto &fresh:freshPairings(cur,changed)){
#ifdef CUT_CHAIN_COVERS
                    if (hasIntermediateCut(base, length, fresh, r, changed)) continue;
#endif
                    Key key{changed,r,k,{},fresh};
                    for(int i=0;i<k;++i)key.inner[i]=inside[i].code;
                    std::vector<int> keep;
                    if(!orbit(key,inside,sym,keep))continue;
                    Pairs after{};int n=0;
                    for(int i=0;i<4;++i)if(!(subset&(1<<i)))after[n++]=pending[i];
                    for(int i=0;i<r;++i)after[n++]=fresh[i];
                    std::sort(after.begin(),after.end());
                    blocks[depth]=changed;advance(cur,after,depth+1,spare-extra,keep);
                    if(nodes>cap)return;
                }
                if(spare-extra-minTail<2 || __builtin_popcount(static_cast<unsigned>(movable))<2)return;
                for(int id:freshCycles(cur,movable,spare-extra-minTail)){
                    const Move &m=moves[id];
                    State next=cur;apply(next,m);inside[k]=m;word[length++]=m;
                    self(self,next,extra+m.n,k+1);--length;if(nodes>cap)return;
                }
            };
            internal(internal,moved,0,0);length=base;if(nodes>cap)return;
        }
    }
    void heads(const State &s,int cost,const std::vector<int> &stabilizer){
        const Pairs pending{3,12,48,192};
        bool active=true;for(int x:pending)active &= legal(s,swaps[x]);
        if(active) {minTail=cost;advance(s,pending,0,slackBudget-cost,stabilizer);}
        if(nodes>cap || cost>=slackBudget/2)return;
        for(const Move &m:moves){
            if(cost+m.n>slackBudget/2)break;
            if(!legal(s,m))continue;
            std::vector<int> nextGroup;bool least=true;
            for(int g:stabilizer){
                auto a=m.men;
                for(int i=0;i<m.n;++i)a[i]=group[g][a[i]];
                int encoded=cycleCode(a,m.n);
                if(encoded<m.code){least=false;break;}
                if(encoded==m.code)nextGroup.push_back(g);
            }
            if(!least)continue;
            State next=s;apply(next,m);word[length++]=m;
            heads(next,cost+m.n,nextGroup);--length;
            if(nodes>cap)return;
        }
    }
    void run(){
#ifdef CUT_CHAIN_SATURATION
        loadSaturationTable();
#endif
#ifdef CUT_CHAIN_SHARD_DEPTH
        configureShard();
        std::cout<<"shard "<<shardIndex<<" of "<<shardCount<<" at depth "<<CUT_CHAIN_SHARD_DEPTH<<"\n";
#endif
#ifdef CUT_CHAIN_SIDE_CAP
        loadSideTable();
#endif
        State initial{};for(int i=0;i<8;++i){initial.partner[i]=i;initial.seen[i]=1<<i;}
        std::vector<int> all(group.size());std::iota(all.begin(),all.end(),0);
#ifdef MARKED_LIMIT
        advance(initial,{3,12,48,192},0,MARKED_LIMIT-4*chainRank,all);
        std::cout<<"rank "<<chainRank<<" limit "<<MARKED_LIMIT<<" nodes "<<nodes<<" tails "<<tails<<"\n";
        for(int c=0;c<=MARKED_LIMIT;++c)if(floorScore(c)<10000)
            std::cout<<"floor "<<c<<" "<<floorScore(c)<<"\n";
        for(auto [key,value]:high)if(value)std::cout<<"high "<<key.first<<" "<<key.second<<" "<<value<<"\n";
        if(nodes>cap)throw std::runtime_error("incomplete marked enumeration");
        std::cout<<"complete 1\n";
        return;
#else
        heads(initial,0,all);
#endif
#ifdef CUT_CHAIN_SIDE_CAP
        std::cerr<<"side_queries "<<sideQueries<<" missing "<<sideMissing<<" pruned "<<sideSkipped<<"\n";
#endif
#ifdef CUT_CHAIN_EXACT
        std::cout << "cut_rank " << chainRank << " exact_maximum " << exactBest << "\nexact_cycles";
        for (int code : exactWord) std::cout << " " << code;
        std::cout << "\n";
#endif
        std::cout<<"complete "<<(nodes<=cap)<<" nodes "<<nodes<<(chainRank == 10 ? " ten_steps " : " rank_" + std::to_string(chainRank) + "_steps ")<<finished<<" scored "<<scored<<" maximum "<<best<<"\nlevels";
        for(auto v:levels)std::cout<<" "<<v;
        std::cout<<"\nhistogram";for(auto [v,k]:histogram)std::cout<<" "<<v<<":"<<k;
        std::cout<<"\ncycles";for(int i=0;i<recordLength;++i)std::cout<<" "<<recordCodes[i];
        std::cout<<"\n";
    }
};
int main(int argc,char **argv){
    Run solver(argc>1?std::atoll(argv[1]):10000000);
    if(argc>2 && std::string(argv[2])!="-"){solver.archive.open(argv[2]);assert(solver.archive);}
    if(argc>3)solver.commute=false;
    solver.run();
    return 0;
}
