#define main dualEditEntry
#include "schedules/dual-edit.cpp"
#undef main
#include <fstream>
#include <sstream>
#include <string>

using Table=std::array<Row,n>;

std::vector<Candidate> makePool(const Table &male,const Table &female,int w,Row identity) {
    std::vector<Candidate> pool;
    Row p=identity;
    do {
        Row inverse;
        for (int i=0;i<n;++i) inverse[p[i]]=i;
        Candidate c{p[0],inverse[w],0,0};
        bool valid=true;
        for (int i=0;i<n && valid;++i) for (int v=0;v<n;++v) {
            if (p[i]==v || (i==0 && v==w)) continue;
            bool wantsW=male[i][v]<male[i][p[i]];
            bool wantsM=female[v][i]<female[v][inverse[v]];
            if (i==0 && wantsM) c.requiredWomen|=1<<v;
            if (v==w && wantsW) c.requiredMen|=1<<i;
            if (i!=0 && v!=w && wantsM && wantsW) {valid=false; break;}
        }
        if (valid) pool.push_back(c);
    } while (std::next_permutation(p.begin(),p.end()));
    return pool;
}

int main() {
    std::ifstream input("latin-connected.txt");
    std::string line;
    std::vector<std::string> rounds;
    while (std::getline(input,line)) if (line.size()==8 && std::isdigit(line[0])) rounds.push_back(line);
    assert(rounds.size()==8);
    Row identity; std::iota(identity.begin(),identity.end(),0);
    for (int m=0;m<n;++m) {
        Table male{},female{};
        Row relabel=identity;
        std::swap(relabel[0],relabel[m]);
        for (int t=0;t<n;++t) for (int i=0;i<n;++i) {
            int j=rounds[t][relabel[i]]-'0';
            male[i][j]=t; female[j][i]=7-t;
        }
        Row baseline;
        for (int w=0;w<n;++w) baseline[male[0][w]]=w;
        for (int w=0;w<n;++w) {
            auto pool=makePool(male,female,w,identity);
            int best=0, changedBest=0;
            Row bestM{},bestW{},order=identity;
            do {
                auto result=optimize(pool,w,order);
                if (order!=baseline) changedBest=std::max(changedBest,result.count);
                if (result.count>best) {
                    best=result.count; bestM=order; bestW=result.order;
                }
            } while (std::next_permutation(order.begin(),order.end()));
            std::cout<<m<<" "<<w<<" "<<best<<" "<<changedBest<<" ";
            for (int v:bestM) std::cout<<v;
            std::cout<<" ";
            for (int i:bestW) std::cout<<relabel[i];
            std::cout<<std::endl;
        }
    }
}
