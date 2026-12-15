#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using Row=std::array<int,8>;
using Word=std::array<int,28>;
using Pairs=std::array<int,4>;
struct State {Row partner, seen, visits; Pairs pending;};
struct Solver {
    Word word{}, witness{};
    std::array<int,12> blocks{}, chosenCross{};
    std::array<long long,13> entered{};
    std::map<int,long long> histogram;
    std::vector<Row> sym;
    long long nodes=0,cap,scored=0;
    int best=0;bool raw;
    explicit Solver(long long limit,bool unquotiented=false):cap(limit),raw(unquotiented) {
        Row id{0,1,2,3,4,5,6,7},p=id;
        do{
            bool ok=true;
            for(int i=0;i<8;++i)ok &= p[i^1]==(p[i]^1);
            if(ok)sym.push_back(p);
        }while(std::next_permutation(p.begin(),p.end()));
        assert(sym.size()==384);
    }
    static int image(int mask,const Row &p){
        int out=0;for(int m=mask;m;m&=m-1)out|=1<<p[__builtin_ctz((unsigned)m)];return out;
    }
    bool orbitMinimal(int depth)const {
        for(const Row &p:sym){
            for(int k=0;k<=depth;++k){
                int s=image(blocks[k],p);
                int x=image(chosenCross[k],p);x=std::min(x,s^x);
                if(s!=blocks[k]){if(s<blocks[k])return false;break;}
                if(x!=chosenCross[k]){if(x<chosenCross[k])return false;break;}
            }
        }
        return true;
    }
    static bool legal(int mask,const State &s){
        int a=__builtin_ctz((unsigned)mask),b=__builtin_ctz((unsigned)(mask&(mask-1)));
        return !(s.seen[a]&(1<<s.partner[b])) && !(s.seen[b]&(1<<s.partner[a]));
    }
    static void execute(int mask,State &s){
        int a=__builtin_ctz((unsigned)mask),b=__builtin_ctz((unsigned)(mask&(mask-1)));
        std::swap(s.partner[a],s.partner[b]);
        s.seen[a]|=1<<s.partner[a];s.seen[b]|=1<<s.partner[b];
        ++s.visits[a];++s.visits[b];
    }
#ifdef CUT_POLYNOMIAL
    std::map<std::array<int,5>,long long> profiles;
    void score(){
        std::array<unsigned,8> last{};
        std::array<unsigned,28> pred{};
        for(int j=0;j<28;++j){
            for(int x=word[j];x;x&=x-1)pred[j]|=last[__builtin_ctz((unsigned)x)];
            for(int x=word[j];x;x&=x-1)last[__builtin_ctz((unsigned)x)]=pred[j]|1u<<j;
        }
        std::array<int,5> counts{};
        auto extend=[&](auto&& self,unsigned remaining,int size)->void{
            assert(size<=4);
            ++counts[size];
            while(remaining){
                int j=31-__builtin_clz(remaining);
                remaining^=1u<<j;
                self(self,remaining & ~pred[j],size+1);
            }
        };
        extend(extend,(1u<<28)-1,0);
        ++profiles[counts];
        ++scored;
    }
#else
    void score(){
        std::array<int,256> b;b.fill(1);
        for(int x:word){
            std::array<int,256> next;
            for(int m=0;m<256;++m) next[m]=b[m&~x]+((m&x)==x?b[m]:0);
            b=next;
        }
        ++histogram[b[255]];++scored;
        if(b[255]>best){best=b[255];witness=word;}
    }
#endif
    void advance(const State &s,int depth){
        if(++nodes>cap)return;
        ++entered[depth];
        if(depth==12){
            State last=s;
            for(int i=0;i<4;++i){int x=s.pending[i];assert(legal(x,last));execute(x,last);word[24+i]=x;}
            for(int m=0;m<8;++m)assert(last.seen[m]==255);
            score();return;
        }
        for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){
            int x=s.pending[i],y=s.pending[j],support=x|y;
            bool feasible=true;
            for(int m=0;m<8;++m){
                int v=s.visits[m]+((support>>m)&1);
                if(v>6 || v+11-depth<6){feasible=false;break;}
            }
            if(!feasible)continue;
            for(int k=depth-1;!raw && k>=0 && !(blocks[k]&support);--k)
                if(blocks[k]>support){feasible=false;break;}
            if(!feasible)continue;
            State next=s;
            execute(x,next);execute(y,next);
            int a=x&-x, c=y&-y, d=y^c;
            for(int z:{a|c,a|d}){
                int z2=support^z;
                if(!legal(z,next) || !legal(z2,next))continue;
                blocks[depth]=support;chosenCross[depth]=std::min(z,z2);
                if(!raw && depth<4 && !orbitMinimal(depth))continue;
                next.pending=s.pending; next.pending[i]=z;next.pending[j]=z2;
                std::sort(next.pending.begin(),next.pending.end());
                word[2*depth]=x;word[2*depth+1]=y;
                advance(next,depth+1);
                if(nodes>cap)return;
            }
        }
    }
    void run(){
        State s{};s.pending={3,12,48,192};
        for(int i=0;i<8;++i){s.partner[i]=i;s.seen[i]=1<<i;}
        advance(s,0);
#ifdef CUT_POLYNOMIAL
        if(nodes>cap)std::abort();
        std::cout<<"nodes "<<nodes<<" words "<<scored<<"\n";
        for(const auto &[coeff,multiplicity]:profiles){
            for(int x:coeff)std::cout<<x<<" ";
            std::cout<<multiplicity<<"\n";
        }
        return;
#endif
        std::cout<<"complete "<<(nodes<=cap)<<" nodes "<<nodes<<" scored "<<scored<<" maximum "<<best<<"\nlevels";
        for(auto n:entered)std::cout<<" "<<n;
        std::cout<<"\nhistogram";for(auto [k,n]:histogram)std::cout<<" "<<k<<":"<<n;
        std::cout<<"\nwitness";for(auto x:witness)std::cout<<" "<<x;std::cout<<std::endl;
    }
};
int main(int argc,char **argv){Solver(argc>1?std::atoll(argv[1]):5000000,argc>2).run();}
