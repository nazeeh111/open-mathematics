// Enumerate a specified number of advances between full swap cuts at order eight.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <vector>
#include <tuple>
#include <string>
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
struct State {Row partner,seen;};
struct Key {
    int support, parts, n;std::array<int,maxInnerMoves> inner;Pairs pairs;
    bool operator<(const Key &b)const{return std::tie(support,parts,n,inner,pairs)<std::tie(b.support,b.parts,b.n,b.inner,b.pairs);}
};
struct Run {
    std::array<std::vector<Move>,256> moves;
    std::array<std::vector<Pairs>,256> pairings;
    std::array<Move,256> swaps;
    std::vector<Row> group;
    std::array<int,11> blocks{};
    Word recordWord{};std::array<int,28> recordCodes{};
    std::array<Move,28> word{};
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
                for(int s=x;s<256;++s)if((s&x)==x)moves[s].push_back(m);
            }while(std::next_permutation(a.begin()+1,a.begin()+n));
        }
        for(auto &list:moves) std::stable_sort(list.begin(),list.end(),[](const Move &a,const Move &b){return a.n<b.n;});
        for(int mask=0;mask<256;++mask)if(__builtin_popcount((unsigned)mask)%2==0){
            Pairs pairs{};
            auto fill=[&](auto &&self,int s,int depth)->void{
                if(!s){Pairs p=pairs;std::sort(p.begin(),p.begin()+depth);pairings[mask].push_back(p);return;}
                int a=s&-s;
                for(int q=s^a;q;q&=q-1){
                    int b=q&-q;pairs[depth]=a|b;self(self,s^a^b,depth+1);pairs[depth]=0;
                }
            };fill(fill,mask,0);
        }
    }
    static bool legal(const State &s,const Move &m){
        for(int k=0;k<m.n;++k)if(s.seen[m.men[k]]&(1<<s.partner[m.men[(k+1)%m.n]]))return false;
        return true;
    }
    static void apply(State &s,const Move &m){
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
    void score(){
        Counts b;b.fill(1);
        for(int j=0;j<length;++j){
            int x=word[j].support;Counts next;
            for(int s=0;s<256;++s)next[s]=b[s&~x]+((s&x)==x?b[s]:0);
            b=next;
        }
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
    void tail(const State &s,int remaining,int used){
        if(used>=minTail)score();
        if(remaining<2)return;
        for(const Move &m:moves[255]){
            if(m.n>remaining)break; if(!legal(s,m))continue;
            State next=s;apply(next,m);word[length++]=m;tail(next,remaining-m.n,used+m.n);--length;
        }
    }
#ifdef CUT_CHAIN_EXCESS
#include "cut-chain-room.hpp"
#endif
    void advance(const State &s,const Pairs &pending,int depth,int slack,const std::vector<int> &sym){
        if(++nodes>cap)return;
        ++levels[depth];
#ifdef CUT_CHAIN_EXCESS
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
        if(depth==chainRank){
            ++finished;State end=s;
            for(int x:pending){assert(legal(end,swaps[x]));apply(end,swaps[x]);word[length++]=swaps[x];}
            tail(end,slack,0);length-=4;return;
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
                for(const auto &fresh:pairings[changed]){
                    bool valid=true;
                    for(int i=0;i<r;++i)if(!legal(cur,swaps[fresh[i]])){valid=false;break;}
                    if(!valid)continue;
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
                if(spare-extra-minTail<2)return;
                for(const Move &m:moves[changed]){
                    if(m.n>spare-extra-minTail)break; if(!legal(cur,m))continue;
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
        for(const Move &m:moves[255]){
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
        State initial{};for(int i=0;i<8;++i){initial.partner[i]=i;initial.seen[i]=1<<i;}
        std::vector<int> all(group.size());std::iota(all.begin(),all.end(),0);
        heads(initial,0,all);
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
}
