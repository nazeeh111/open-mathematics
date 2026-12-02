#include "fixed-xor-graph.hpp"
#include <fstream>
#include <set>
#include <sstream>
#include <string>
using namespace fixedxor;
using Table=std::array<Row,8>;
using WideBound=std::array<unsigned,256>;
unsigned wideUpdate(const WideBound &b,int s,int x) {
    return b[s&~x]+((s&x)==x ? b[s] : 0u);
}
using Weights=std::vector<std::pair<int,int>>;

struct General {
    const Table &order;
    Table rank;
    std::vector<Row> matchings;
    std::array<std::vector<int>,57> layers;
    std::vector<int> lookup,codes,sinks;
    std::vector<std::vector<Edge>> previous;
    std::vector<bool> built;
    std::vector<WideBound> envelope;
    std::vector<std::set<Weights>> seen;
    std::vector<int> path,witness;
    long long edges=0,states=0,checks=0;
    int record,envelopePeak=0;

    General(const Table &men,int floor):order(men),lookup(1<<24,-1),record(floor) {
        for (int i=0;i<8;++i) {
            Row sorted=men[i]; std::sort(sorted.begin(),sorted.end());
            for(int w=0;w<8;++w) {assert(sorted[w]==w); rank[i][men[i][w]]=w;}
        }
        Row p{0,1,2,3,4,5,6,7};
        do {
            int id=matchings.size(), key=Graph::code(p), height=0;
            for(int i=0;i<8;++i) height+=rank[i][p[i]];
            matchings.push_back(p); codes.push_back(key); lookup[key]=id;
            layers[height].push_back(id);
        } while(std::next_permutation(p.begin(),p.end()));
        envelope.resize(matchings.size()); previous.resize(matchings.size());
        seen.resize(matchings.size()); built.resize(matchings.size());
        // A path may start at any matching, with no events and B(S)=1.
        for(auto &b:envelope) b.fill(1);
        for (const auto &layer:layers) for(int u:layer) {
            bool sink=true;
            neighbors(u,true,[&](int v,int x) {
                sink=false; ++edges;
                for (int s=0;s<256;++s) {
                    unsigned value=wideUpdate(envelope[u],s,x);
                    envelope[v][s]=std::max<unsigned>(envelope[v][s],value);
                }
            });
            if (sink) {sinks.push_back(u);envelopePeak=std::max<int>(envelopePeak,envelope[u][255]);}
        }
    }

    template<class Accept>
    void neighbors(int u,bool forward,Accept accept) {
        const Row &p=matchings[u];
        Row available{};
        for (int i=0;i<8;++i) for (int j=0;j<8;++j) {
            int delta=rank[i][p[j]]-rank[i][p[i]];
            if (forward ? delta>0 : delta<0) available[i]|=1<<j;
        }
        for (int first=0;first<7;++first) {
            auto extend=[&](auto &&self,int last,int used,int code)->void {
                if (available[last] & (1<<first)) {
                    int next=code^((p[last]^p[first])<<(3*last));
                    accept(lookup[next],used);
                }
                int choices=available[last]&~used&~((2<<first)-1);
                while(choices) {
                    int j=__builtin_ctz((unsigned)choices); choices&=choices-1;
                    self(self,j,used|(1<<j),code^((p[last]^p[j])<<(3*last)));
                }
            };
            extend(extend,first,1<<first,codes[u]);
        }
    }

    void search(int v,const Weights &weights) {
        if (!seen[v].insert(weights).second) return;
        ++states;
        if (!built[v]) {
            neighbors(v,false,[&](int u,int x){previous[v].push_back({u,x});}); built[v]=true;
        }
        if(previous[v].empty()) {
            int count=0; for (auto [s,w]:weights) count+=w;
            if (count>record) {record=count;witness=path;}
            return;
        }
        for (auto [u,x]:previous[v]) {
            ++checks;
            long long bound=0;
            for (auto [s,w]:weights) bound+=(long long)w*wideUpdate(envelope[u],s,x);
            if (bound<=record) continue;
            std::array<int,256> coef{};
            for (auto [s,w]:weights) {
                coef[s&~x]+=w; if ((s&x)==x) coef[s]+=w;
            }
            Weights next;
            for (int s=0;s<256;++s) if(coef[s]) next.emplace_back(s,coef[s]);
            path.push_back(u); search(u,next); path.pop_back();
        }
    }

    void solve() {
        for (int t:sinks) if (envelope[t][255]>record) {
            path={t}; search(t,{{255,1}});
        }
    }

    void outputWitness() const {
        if(witness.empty()) return;
        std::cout<<"path";
        for(auto it=witness.rbegin();it!=witness.rend();++it) {
            std::cout<<' '; for(int w:matchings[*it]) std::cout<<w;
        }
        std::cout<<'\n';
        Table women; Row lengths{}; std::array<int,8> seenMen{};
        for(int v:witness) for (int m=0;m<8;++m) {
            int w=matchings[v][m];
            if(!(seenMen[w]&(1<<m))) {women[w][lengths[w]++]=m; seenMen[w]|=1<<m;}
        }
        for (int w=0;w<8;++w) for (int i=0;i<8;++i)
            if (!(seenMen[w]&(1<<i))) women[w][lengths[w]++]=i;
        for (const auto &side:{order,women}) {
            std::cout<<"lists";
            for (const Row &r:side) {std::cout<<' ';for (int w:r) std::cout<<w;}
            std::cout<<'\n';
        }
        Table female;
        for (int w=0;w<8;++w) for(int r=0;r<8;++r) female[w][women[w][r]]=r;
        int stable=0;
        for (const Row &p:matchings) {
            Row inv; for(int i=0;i<8;++i) inv[p[i]]=i;
            bool ok=true;
            for(int i=0;i<8 && ok;++i) for(int j=0;j<rank[i][p[i]];++j) {
                int w=order[i][j]; if(female[w][i]<female[w][inv[w]]) {ok=false;break;}
            }
            if(ok) {
                ++stable;
                if (record>268) {std::cout<<"stable ";for(int w:p)std::cout<<w;std::cout<<'\n';}
            }
        }
        std::cout<<"direct_stable "<<stable<<std::endl;
        if(stable!=record) {std::cerr<<"path/realization count mismatch\n";std::abort();}
    }
};

Row readRow(const std::string &s) {
    assert(s.size()==8); Row row;
    for(int i=0;i<8;++i) {assert(s[i]>='0' && s[i]<='7'); row[i]=s[i]-'0';}
    return row;
}

void run(const Table &men,int floor,int index) {
    General solver(men,floor); solver.solve();
    std::cout<<"index "<<index<<" floor "<<floor<<" record "<<solver.record<<" upper "<<solver.envelopePeak
             <<" edges "<<solver.edges<<" sinks "<<solver.sinks.size()<<" states "<<solver.states
             <<" checks "<<solver.checks<<std::endl;
    solver.outputWitness();
}

int main(int argc,char **argv) {
    std::string mode=argc>1?argv[1]:"catalogue";
    if (mode=="profile") {
        Table order; std::string token;
        for(Row &r:order) {std::cin>>token;r=readRow(token);}
        run(order,argc>2?std::atoi(argv[2]):1,0);
        return 0;
    }
    if (mode!="catalogue") return 2;
    std::ifstream file("latin-maximizers.txt"); assert(file);
    std::map<int,std::vector<Table>,std::greater<int>> jobs;
    int value=0; std::string line;
    while(std::getline(file,line)) {
        std::istringstream fields(line); std::string tag; fields>>tag;
        if(tag=="count") fields>>value;
        if(tag!="schedule") continue;
        Table men;
        for(int t=0;t<8;++t) {
            std::string token;fields>>token; Row round=readRow(token);
            for(int m=0;m<8;++m) men[m][t]=round[m];
        }
        jobs[value].push_back(men);
    }
    for (const auto &[floor,tables]:jobs) {
        for (int i=0;i<(int)tables.size();++i) run(tables[i],floor,i+1);
    }
}
