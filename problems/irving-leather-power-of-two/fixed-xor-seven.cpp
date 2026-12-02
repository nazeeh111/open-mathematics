#include "fixed-xor-graph.hpp"
#include <set>
using namespace fixedxor;
using Weights=std::vector<std::pair<int,int>>;
struct Seven {
    std::vector<Row> matchings;
    std::vector<int> codes,lookup,ends;
    std::array<std::vector<int>,50> layers;
    std::vector<Bound> envelope;
    std::array<std::vector<Bound>,8> excluded;
    bool refine;
    std::vector<std::vector<Edge>> prev;
    std::vector<bool> built;
    std::vector<std::map<Weights,std::vector<int>>> seen;
    std::vector<int> path,witness;
    long long edges=0, nodes=0, checked=0, limit;
    int best=268, peak=0, done=0;
    bool complete=true;
    explicit Seven(long long cap,bool conditional):lookup(1<<24,-1),refine(conditional),limit(cap) {
        Row p{0,1,2,3,4,5,6,7};
        do {
            int id=matchings.size(),code=Graph::code(p),h=0;
            for(int i=1;i<8;++i) h+=p[i]^i;
            layers[h].push_back(id); matchings.push_back(p); codes.push_back(code); lookup[code]=id;
        } while(std::next_permutation(p.begin(),p.end()));
        envelope.resize(matchings.size());for(auto &v:envelope)v.fill(1);
        if (refine) for (auto &table:excluded) {
            table.resize(matchings.size());
            for(auto &entry:table) entry.fill(1);
        }
        prev.resize(matchings.size()); built.resize(matchings.size()); seen.resize(matchings.size());
        for(const auto &layer:layers) for(int u:layer) {
            bool fixedSink=true;
            neighbors(u,true,[&](int v,int x){
                ++edges;
                if (!(x&1)) fixedSink=false;
                for(int s=0;s<256;++s) {
                    unsigned val=update(envelope[u],s,x);
                    if(val>65535)std::abort();
                    envelope[v][s]=std::max<unsigned>(envelope[v][s],val);
                }
                if (refine) for(int f=0;f<8;++f) {
                    if (matchings[u][0]==f || matchings[v][0]==f) continue;
                    auto &table=excluded[f];
                    for (int s=0;s<256;++s)
                        table[v][s]=std::max<unsigned>(table[v][s],update(table[u],s,x));
                }
            });
            if(fixedSink) ends.push_back(u);
        }
        std::sort(ends.begin(),ends.end(),[&](int u,int v){return envelope[u][255]>envelope[v][255];});
        peak=envelope[ends[0]][255];
    }
    template<class Accept> void neighbors(int u,bool forward,Accept accept) {
        const Row &p=matchings[u]; Row options{};
        options[0]=254;
        for(int i=1;i<8;++i) for(int j=0;j<8;++j) {
            int delta=(i^p[j])-(i^p[i]);
            if(forward?delta>0:delta<0) options[i]|=1<<j;
        }
        for(int root=0;root<7;++root) {
            auto visit=[&](auto &&self,int last,int used,int code)->void{
                if(options[last]&(1<<root)) accept(lookup[code^((p[last]^p[root])<<(3*last))],used);
                int choices=options[last]&~used&~((2<<root)-1);
                while(choices) {
                    int j=__builtin_ctz((unsigned)choices);choices&=choices-1;
                    self(self,j,used|(1<<j),code^((p[last]^p[j])<<(3*last)));
                }
            };
            visit(visit,root,1<<root,codes[u]);
        }
    }
    void search(int v,int visited,const Weights &weights) {
        if(!complete) return;
        auto &old=seen[v][weights];
        for(int m:old) if((m&~visited)==0) return;
        old.erase(std::remove_if(old.begin(),old.end(),[&](int m){return (visited&~m)==0;}),old.end());
        old.push_back(visited);
        if(++nodes>limit){complete=false;return;}
        int score=0; for(auto [s,w]:weights)score+=w;
        if(score>best){
            best=score;witness=path;std::cout<<"record "<<best<<" reversed";
            for(int u:path){std::cout<<" ";for(int w:matchings[u])std::cout<<w;}
            std::cout<<std::endl;
        }
        if(!built[v]) {neighbors(v,false,[&](int u,int x){ prev[v].push_back({u,x});});built[v]=true;}
        for(auto [u,x]:prev[v]){
            if((x&1) && (visited & (1<<matchings[u][0])))continue;
            ++checked;
            int bound=0; for(auto [s,w]:weights) bound+=w*update(envelope[u],s,x);
            if(bound<=best)continue;
            if(refine) {
                int forbidden=visited & ~(1<<matchings[u][0]);
                while(forbidden) {
                    int f=__builtin_ctz((unsigned)forbidden); forbidden&=forbidden-1;
                    int sub=0;
                    for (auto [s,w]:weights)sub+=w*update(excluded[f][u],s,x);
                    bound=std::min(bound,sub);
                    if(bound<=best)break;
                }
                if(bound<=best)continue;
            }
            std::array<int,256> coef{};
            for(auto [s,w]:weights){coef[s&~x]+=w;if((s&x)==x)coef[s]+=w;}
            Weights child;
            for(int s=0;s<256;++s)if(coef[s])child.emplace_back(s,coef[s]);
            path.push_back(u);search(u,visited|(1<<matchings[u][0]),child);path.pop_back();
            if(!complete)return;
        }
    }
    void run(){
        std::cout<<"edges "<<edges<<" endpoints "<<ends.size()<<" envelope "<<peak<<std::endl;
        for(int v:ends) {
            if(envelope[v][255]>best){path={v};search(v,1<<matchings[v][0],{{255,1}});}
            if(!complete)break;
            ++done;
        }
        std::cout<<"complete "<<complete<<" processed_endpoints "<<done<<" nodes "<<nodes
                 <<" checked "<<checked<<" best "<<best<<std::endl;
    }
};
int main(int argc,char **argv){
    Seven search(argc>1?std::atoll(argv[1]):1000000,argc<3 || std::string(argv[2])!="plain");search.run();return 0;
}
