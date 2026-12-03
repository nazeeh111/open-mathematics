// Enumerate outward histories after the saturated six prefix, with a pure pair vector.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Bits=std::uint64_t;
constexpr Bits lanes=0x0101010101010101ULL, diagonal=0x8040201008040201ULL;
struct Ideal {unsigned char live, units;};
struct Move {int support, n; std::array<int,8> cycle;};
constexpr int maxCost = 24;
constexpr int maxDepth = (maxCost - 8) / 2;
struct Search {
    int cap,node=0,limit;bool ranked=false;
    std::array<std::array<int,maxCost+1>,5> rankScore{};
    std::array<std::array<std::vector<Move>,maxCost+1>,5> rankWitness{};
    std::array<std::array<Ideal,7*(1<<maxDepth)>,maxDepth+1> ideals{};
    std::array<int,maxCost+1> maximum{};
    std::array<std::vector<Move>,maxCost+1> witness;
    std::array<Move,maxDepth> path{};
    std::array<int,256> units{};
    std::array<int,maxCost+1> byCost{};
    explicit Search(int steps,int budget):cap(steps),limit(budget) {
        assert(8<=budget && budget<=maxCost);
        for(auto &row:rankScore)row.fill(-1);
        for(int s=0;s<256;++s)for(int i=0;i<8;++i)if(s&(1<<i))units[s]|=1<<(i/2);
        ideals[0][0]={15,0};
        for(int j=1;j<=3;++j)ideals[0][j]={15,12};
        ideals[0][4]={63,12};ideals[0][5]={207,12};ideals[0][6]={255,12};
    }
    int directionalRank(int depth)const {
        std::array<int,8+maxDepth> supports{3,12,48,192,80,160,48,192};
        for(int i=0;i<depth;++i)supports[8+i]=path[i].support;
        int n=8+depth;
        std::array<unsigned,8+maxDepth> pred{},adj{};
        std::array<unsigned,8> last{},choices{};
        for(int j=0;j<n;++j) {
            unsigned x=supports[j],bit=1U<<j;
            for(unsigned m=x;m;m&=m-1)pred[j]|=last[__builtin_ctz(m)];
            for(unsigned m=x;m;m&=m-1)last[__builtin_ctz(m)]=pred[j]|bit;
            if(__builtin_popcount(x)==2)
                for(unsigned m=x;m;m&=m-1)choices[__builtin_ctz(m)]|=bit;
            adj[j]=pred[j]|bit;
            for(unsigned a=pred[j];a;a&=a-1)adj[__builtin_ctz(a)]|=bit;
        }
        std::vector<unsigned> heads;
        auto cuts=[&](auto &&self,int men,unsigned excluded,unsigned head)->void {
            if(!men){heads.push_back(head);return;}
            for(unsigned a=choices[__builtin_ctz((unsigned)men)]&~excluded;a;a&=a-1){
                int j=__builtin_ctz(a),x=supports[j];
                if(!(x&~men))self(self,men^x,excluded|adj[j],head|pred[j]);
            }
        };cuts(cuts,255,0,0);
        std::sort(heads.begin(),heads.end());
        std::vector<int> ranks(heads.size());int best=0;
        for(size_t i=0;i<heads.size();++i){
            if(i)assert(heads[i]!=heads[i-1]);
            for(size_t j=0;j<i;++j)if(!(heads[j]&~heads[i]))ranks[i]=std::max(ranks[i],ranks[j]+1);
            best=std::max(best,ranks[i]);
        }
        return best;
    }
    void visit(Bits graph,const std::array<int,8> &causes,int depth,int used,int n,int score) {
        if(++node>cap)return;
        ++byCost[used];
        if(score>maximum[used]){maximum[used]=score;witness[used].assign(path.begin(),path.begin()+depth);}
        if(ranked){
            bool needed=false;
            for(int q=2;q<=4 && 4*q<=used;++q)needed|=score>rankScore[q][used];
            if(needed) {
                int q=directionalRank(depth);assert(q>=2 && 4*q<=used);
                if(q<=4 && score>rankScore[q][used]){
                    rankScore[q][used]=score;rankWitness[q][used].assign(path.begin(),path.begin()+depth);
                }
            }
        }
        if(used+2>limit)return;
        Move m{};
        auto close=[&](int sup,int len){
            // Commute disjoint consecutive events to the least support order.
            for(int i=depth-1;i>=0 && !(path[i].support&sup);--i)
                if(path[i].support>sup)return;
            int causal=0;
            for(int k=0;k<len;++k)causal|=causes[m.cycle[k]];
            // The principal ideal of such an event would enlarge a two-unit coefficient.
            if(__builtin_popcount((unsigned)causal)<3)return;
            auto nextCause=causes;
            Bits next=graph&~(lanes*unsigned(sup));
            for(int k=0;k<len;++k) {
                int i=m.cycle[k],j=m.cycle[(k+1)%len];
                nextCause[i]=causal;next|=((graph>>j)&lanes)<<i;
            }
            next&=~diagonal;
            int cnt=n,gain=0;
            auto &old=ideals[depth];auto &after=ideals[depth+1];
            for(int j=0;j<n;++j){
                auto [live,t]=old[j];after[j]={static_cast<unsigned char>(live&~sup),t};
                if((live&sup)!=sup)continue;
                int v=t|units[sup];assert(__builtin_popcount((unsigned)v)>=3);
                after[cnt++]={live,static_cast<unsigned char>(v)};
                gain+=5-__builtin_popcount((unsigned)v);
            }
            assert(cnt<=(int)after.size());
            m.support=sup;m.n=len;path[depth]=m;
            visit(next,nextCause,depth+1,used+len,cnt,score+gain);
        };
        for(int root=0;root<7 && node<=cap;++root){
            m.cycle[0]=root;
            auto extend=[&](auto &&self,int last,int sup,int len)->void {
                unsigned edges=(graph>>(8*last))&255U;
                if(edges&(1U<<root))close(sup,len);
                if(len+used>=limit || node>cap)return;
                unsigned opts=edges&~sup&~((2U<<root)-1);
                while(opts && node<=cap){int j=__builtin_ctz(opts);opts&=opts-1;
                    m.cycle[len]=j;self(self,j,sup|(1<<j),len+1);}
            };extend(extend,root,1<<root,1);
        }
    }
    void run(int from,int to){
        assert(from/2!=to/2 && from<4 && to<4);
        Bits graph=0;
        for(int i=0;i<8;++i)for(int j=0;j<8;++j)
            if((i<4)!=(j<4) || (i==from && j==to)) graph|=Bits{1}<<(8*i+j);
        visit(graph,{1,1,2,2,12,12,12,12},0,8,7,24);
        std::cout<<"complete "<<(node<=cap)<<" nodes "<<node<<" singleton "<<from<<" "<<to<<"\n";
        for(int d=8;d<=limit;++d){
            std::cout<<"cost "<<d<<" histories "<<byCost[d]<<" exact "<<maximum[d]<<" at_most "
                     <<*std::max_element(maximum.begin(),maximum.begin()+d+1)<<" suffix";
            for(const Move &m:witness[d]){std::cout<<" ";for(int j=0;j<m.n;++j)std::cout<<m.cycle[j];}
            std::cout<<"\n";
        }
        if(ranked)for(int q=2;q<=4;++q)for(int d=8;d<=limit;++d){
            std::cout<<"ranked "<<q<<" cost "<<d<<" exact "<<rankScore[q][d]<<" at_most "
                     <<*std::max_element(rankScore[q].begin(),rankScore[q].begin()+d+1)<<" suffix";
            for(const Move &m:rankWitness[q][d]){std::cout<<" ";for(int j=0;j<m.n;++j)std::cout<<m.cycle[j];}
            std::cout<<"\n";
        }
    }
};
int main(int argc,char **argv){
    int limit=argc>1?std::atoi(argv[1]):20,cap=argc>2?std::atoi(argv[2]):15000000;
    Search s(cap,limit);s.ranked=argc>5;s.run(argc>3?std::atoi(argv[3]):0,argc>4?std::atoi(argv[4]):2);
    return 0;
}
