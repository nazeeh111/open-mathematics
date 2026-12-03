// Exhaust all eleven-step chains of four-swap cuts with at most 56 participations.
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
using Row=std::array<int,8>;
using Pairs=std::array<int,4>;
using Word=std::array<int,28>;
using Counts=std::array<int,256>;
struct Move {int support,n;std::array<int,4> men;int code;};
struct State {Row partner,seen;};
struct Key {
    int support, parts, n;std::array<int,2> inner;Pairs pairs;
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
    static int cycleCode(std::array<int,4> a,int n){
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
            if(n<2 || n>4)continue;
            std::array<int,4>a{};int j=0;
            for(int i=0;i<8;++i)if(x&(1<<i))a[j++]=i;
            do{
                Move m{x,n,a,cycleCode(a,n)};if(n==2)swaps[x]=m;
                for(int s=x;s<256;++s)if((s&x)==x)moves[s].push_back(m);
            }while(std::next_permutation(a.begin()+1,a.begin()+n));
        }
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
    bool orbit(const Key &key,const std::array<Move,2> &inner,const std::vector<int> &sym,std::vector<int> &keep)const{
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
    void score(){
        Counts b;b.fill(1);
        for(int j=0;j<length;++j){
            int x=word[j].support;Counts next;
            for(int s=0;s<256;++s)next[s]=b[s&~x]+((s&x)==x?b[s]:0);
            b=next;
        }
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
        for(const Move &m:moves[255])if(m.n<=remaining && legal(s,m)){
            State next=s;apply(next,m);word[length++]=m;tail(next,remaining-m.n,used+m.n);--length;
        }
    }
    void advance(const State &s,const Pairs &pending,int depth,int slack,const std::vector<int> &sym){
        if(++nodes>cap)return;
        ++levels[depth];
        if(depth==11){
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
            std::array<Move,2> inside{};
            auto internal=[&](auto &&self,const State &cur,int extra,int k)->void{
                for(const auto &fresh:pairings[changed]){
                    bool valid=true;
                    for(int i=0;i<r;++i)if(!legal(cur,swaps[fresh[i]])){valid=false;break;}
                    if(!valid)continue;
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
                for(const Move &m:moves[changed])if(m.n<=spare-extra-minTail && legal(cur,m)){
                    State next=cur;apply(next,m);inside[k]=m;word[length++]=m;
                    self(self,next,extra+m.n,k+1);--length;if(nodes>cap)return;
                }
            };
            internal(internal,moved,0,0);length=base;if(nodes>cap)return;
        }
    }
    void start(int ht){
        State init{};for(int i=0;i<8;++i){init.partner[i]=i;init.seen[i]=1<<i;}
        Pairs pending{3,12,48,192};
        std::vector<int> all(group.size());std::iota(all.begin(),all.end(),0);
        if(!ht)advance(init,pending,0,4,all);
        else for(const Move &h:moves[255])if(h.n==2){
            bool minimal=true;std::vector<int> stabilizer;
            for(int g:all){int x=image(h.support,group[g]);if(x<h.support){minimal=false;break;}if(x==h.support)stabilizer.push_back(g);}
            if(!minimal)continue;
            State s=init;apply(s,h);
            bool ok=true;for(int x:pending)ok &= legal(s,swaps[x]);
            if(ok){minTail=2;word[length++]=h;advance(s,pending,0,2,stabilizer);--length;}
        }
    }
    void run(){
        start(0);if(nodes<=cap)start(2);
        std::cout<<"complete "<<(nodes<=cap)<<" nodes "<<nodes<<" eleven_steps "<<finished<<" scored "<<scored<<" maximum "<<best<<"\nlevels";
        for(auto v:levels)std::cout<<" "<<v;
        std::cout<<"\nhistogram";for(auto [v,k]:histogram)std::cout<<" "<<v<<":"<<k;
        std::cout<<"\ncycles";for(int i=0;i<recordLength;++i)std::cout<<" "<<recordCodes[i];
        std::cout<<"\n";
    }
};
int main(int argc,char **argv){
    Run solver(argc>1?std::atoll(argv[1]):10000000);
    if(argc>2 && std::string(argv[2])!="-") {solver.archive.open(argv[2]);assert(solver.archive);}
    if(argc>3)solver.commute=false;
    solver.run();
}
