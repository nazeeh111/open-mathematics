#define main gapSearchEntry
#include "gap-search.cpp"
#undef main
#define main scheduleSearchEntry
#include "schedules/search.cpp"
#undef main
#include <map>
#include <set>

using Chain=std::array<Row,7>;
using Key=std::array<unsigned char,56>;

Key encode(const Chain &chain) {
    // Identify the shores via the first round. The other rounds become permutations of men.
    Row inverse;
    for (int i=0;i<8;++i) inverse[chain[0][i]]=i;
    Chain maps;
    for (int t=0;t<7;++t) for (int i=0;i<8;++i) maps[t][i]=inverse[chain[t][i]];
    Key best; best.fill(255);
    for (int start=0;start<8;++start) {
        Row number, order;
        number.fill(-1); number[start]=0; order[0]=start; int reached=1;
        for (int k=0;k<reached;++k) for (const Row &p:maps) {
            int v=p[order[k]];
            if (number[v]<0) {number[v]=reached; order[reached++]=v;}
        }
        assert(reached==8);
        Key code;
        for (int t=0;t<7;++t) for (int i=0;i<8;++i) code[8*t+i]=number[maps[t][order[i]]];
        best=std::min(best,code);
    }
    return best;
}

Key canonical(const Schedule &schedule,int skip) {
    Chain chain, opposite;
    int t=0;
    for (int k=0;k<8;++k) if (k!=skip) {
        chain[t]=schedule[k];
        for (int i=0;i<8;++i) opposite[6-t][schedule[k][i]]=i;
        ++t;
    }
    return std::min(encode(chain),encode(opposite));
}

struct ChainInfo {
    int sources[2]{}, seedPeak=-1;
    Schedule schedule{}; int omitted=-1;
};

void registerTable(const Table &table,int type,std::map<Key,ChainInfo> &chains) {
    Schedule rounds;
    for (int m=0;m<8;++m) for (int w=0;w<8;++w) rounds[table[m][w]][m]=w;
    int score=Counter(table).count();
    for (int k=0;k<8;++k) {
        auto &info=chains[canonical(rounds,k)];
        ++info.sources[type];
        if (score>info.seedPeak) { info.seedPeak=score; info.schedule=rounds; info.omitted=k; }
    }
}

std::map<Key,ChainInfo> collect() {
    Row identity{0,1,2,3,4,5,6,7}, order=identity;
    std::vector<Row> linear;
    do {
        bool good=true;
        for (int i=0;i<8;++i) for (int j=0;j<8;++j) good &= order[i^j]==(order[i]^order[j]);
        if (good) linear.push_back(order);
    } while (std::next_permutation(order.begin()+1,order.end()));
    std::map<Key,ChainInfo> chains;
    int seeds=0;
    std::set<Table> oneTrade;
    do {
        bool minimal=true;
        for (const auto &p:linear) {
            Row image;
            for (int i=0;i<8;++i) image[i]=p[order[i]];
            if (image<order) {minimal=false; break;}
        }
        if (!minimal) continue;
        Table table;
        for (int t=0;t<8;++t) for (int i=0;i<8;++i) table[i][i^order[t]]=t;
        registerTable(table,0,chains); ++seeds;
        auto adjacent=trades(table);
        oneTrade.insert(adjacent.begin(),adjacent.end());
    } while (std::next_permutation(order.begin()+1,order.end()));
    assert(seeds==30 && oneTrade.size()==3360);
    for (const Table &t:oneTrade) registerTable(t,1,chains);
    return chains;
}

bool excess(Search &s,int j) {
    ++s.nodes;
    for (int g=0;g<9;++g) {
        int count=s.extend(j,g);
        if (count<=268) continue;
        if (j==7) {s.winner=s.gaps; s.best=count; return true;}
        if (excess(s,j+1)) return true;
    }
    return false;
}

void improveOutside(Search &s,int j,int &record) {
    ++s.nodes;
    for (int g=0;g<9;++g) {
        int count=s.extend(j,g);
        if (count<=record) continue;
        if (j<7) improveOutside(s,j+1,record);
        else if (!s.complementary()) {record=count; s.winner=s.gaps; s.best=count;}
    }
}

int main(int argc,char **argv) {
    bool outside=(argc==2 && std::string(argv[1])=="outside");
    if (argc>1 && !outside) return 2;
    auto classes=collect();
    std::vector<std::pair<Key,ChainInfo>> jobs(classes.begin(),classes.end());
    std::stable_sort(jobs.begin(),jobs.end(),[](const auto &a,const auto &b) {
        if (bool(a.second.sources[0]) != bool(b.second.sources[0])) return bool(a.second.sources[0]);
        return a.second.seedPeak>b.second.seedPeak;
    });
    int seedClasses=0, rawSeeds=0, rawTrades=0;
    for (const auto &[key,job]:jobs) {
        seedClasses+=job.sources[0]>0; rawSeeds+=job.sources[0]; rawTrades+=job.sources[1];
    }
    std::cout<<"chain_classes "<<jobs.size()<<" seed_classes "<<seedClasses
             <<" seed_deletions "<<rawSeeds<<" trade_deletions "<<rawTrades<<std::endl;
    int index=0, outsideRecord=247; long long nodes=0;
    for (const auto &[key,job]:jobs) {
        Search s(job.schedule,job.omitted);
        if (outside) {
            int old=outsideRecord;
            improveOutside(s,0,outsideRecord);
            ++index; nodes+=s.nodes;
            if (old<outsideRecord) {
                std::cout<<"record "<<outsideRecord<<" class "<<index<<" omitted "<<job.omitted<<" gaps ";
                for (int g:s.winner) std::cout<<g;
                std::cout<<"\n";
                for (const Row &p:job.schedule) {
                    for (int w:p) std::cout<<w;
                    std::cout<<"\n";
                }
            }
            continue;
        }
        bool hit=excess(s,0);
        std::cout<<++index<<" "<<job.sources[0]<<" "<<job.sources[1]<<" "<<job.seedPeak<<" "
                 <<s.candidateCount<<" "<<s.nodes<<" "<<(hit?s.best:0)<<std::endl;
        nodes+=s.nodes;
        if (hit) {
            std::cout<<"omitted "<<job.omitted<<" gaps ";
            for (int g:s.winner) std::cout<<g;
            std::cout<<"\n";
            for (const Row &p:job.schedule) {
                for (int w:p) std::cout<<w;
                std::cout<<"\n";
            }
            return 0;
        }
    }
    if (outside) std::cout<<"covered "<<index<<" nodes "<<nodes<<" noncomplementary_max "<<outsideRecord<<std::endl;
    else std::cout<<"covered "<<index<<" nodes "<<nodes<<" excess 0"<<std::endl;
    return 0;
}
