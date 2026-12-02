#define main gapSearchEntry
#include "gap-search.cpp"
#undef main
#define main classificationEntry
#include "latin-maximizers.cpp"
#undef main
#include <sstream>

Schedule keyFor(const Schedule &s,int k) {
    Schedule direct, reverse;
    int t=0;
    for (int u=0;u<8;++u) if (u!=k) {
        direct[t]=s[u];
        for (int i=0;i<8;++i) reverse[6-t][s[u][i]]=i;
        ++t;
    }
    direct[7]=s[k];
    for(int i=0;i<8;++i) reverse[7][s[k][i]]=i;
    return std::min(canonical(direct),canonical(reverse));
}

void improve(Search &search,int j,int &record) {
    ++search.nodes;
    for (int g=0;g<9;++g) {
        int score=search.extend(j,g);
        if (score<=record) continue;
        if (j<7) improve(search,j+1,record);
        else if (!search.complementary()) {record=score; search.winner=search.gaps;}
    }
}

int main() {
    std::ifstream file("latin-maximizers.txt");
    std::map<Schedule,std::array<int,2>> multiplicity;
    std::string line; int seedScore=0;
    while (std::getline(file,line)) {
        std::istringstream words(line);
        std::string tag; words>>tag;
        if (tag=="count") words>>seedScore;
        if (tag!="schedule") continue;
        Schedule s;
        for (Row &r:s) {
            std::string encoded; words>>encoded;
            assert(encoded.size()==8);
            for (int i=0;i<8;++i) r[i]=encoded[i]-'0';
        }
        for(int k=0;k<8;++k) ++multiplicity[keyFor(s,k)][seedScore==268];
    }
    std::array<int,2> raw{}, represented{};
    long long nodes=0;
    int record=247;
    for (const auto &[s, counts]:multiplicity) {
        for(int i=0;i<2;++i) {raw[i]+=counts[i]; represented[i]+=counts[i]>0;}
        Search search(s,7);
        int old=record;
        improve(search,0,record);
        nodes+=search.nodes;
        if (record>old) {
            std::cout<<"record "<<record<<" gaps "; for(int g:search.winner) std::cout<<g;
            std::cout<<'\n';
            for (const Row &r:s) {for (int x:r) std::cout<<x; std::cout<<'\n';}
        }
    }
    assert(raw[0]==256 && raw[1]==48);
    std::cout<<"all_classes "<<multiplicity.size()<<" runner_classes "<<represented[0]
             <<" maximum_classes "<<represented[1]<<" raw_runner "<<raw[0]<<" raw_maximum "<<raw[1]
             <<" nodes "<<nodes<<" noncomplementary_max "<<record<<std::endl;
}
