// All size-eight Latin schedules whose consecutive bijections differ by pair exchanges.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>
using Mask = unsigned;
using Row = std::array<int, 8>;
using State = std::array<int, 16>;
struct Round { Row partner; std::array<Mask,16> unions; };
std::vector<Round> rounds;
std::array<std::array<std::array<unsigned,16>,105>,105> compatible;
std::array<std::int64_t, 8> visited{};
std::array<int, 8> example{}, path{};
int best = 0;
std::int64_t ties = 0;
void generate(Row partner, Mask used, std::vector<Mask> pairs) {
    if (used == 255) {
        Round r{partner, {}};
        for(int s=1;s<16;++s) r.unions[s]=r.unions[s&(s-1)]|pairs[__builtin_ctz(s)];
        rounds.push_back(r);
        return;
    }
    int i=__builtin_ctz(255^used);
    for(int j=i+1;j<8;++j) if(!(used>>j&1)){
        partner[i]=j; partner[j]=i;
        Mask pair=(1u<<i)|(1u<<j);
        pairs.push_back(pair); generate(partner,used|pair,pairs); pairs.pop_back();
    }
}
using Layers = std::array<std::vector<int>,9>;
Layers canonical;
std::int64_t failedMajorization = 0, failedMixture = 0;
int worstTriple=0, worstRequired=0;
std::array<int,256> completeFirstPairs{};
void checkBoundary() {
    State suffix{};
    suffix.fill(1);
    for(int t=5;t>=0;--t) {
        State previous{};
        for(int j=0;j<16;++j)
            for(unsigned b=compatible[path[t]][path[t+1]][j];b;b&=b-1)
                previous[__builtin_ctz(b)]+=suffix[j];
        suffix=previous;
    }
    // Subset zeta transform gives the number of legal starts within each support.
    for(int bit=1;bit<16;bit*=2) for(int s=0;s<16;++s)
        if(s&bit) suffix[s]+=suffix[s^bit];
    // Three quartet hierarchies correspond to the splits 12|34, 13|24, 14|23.
    int required=0;
    for(int mask:{3,5,9}) required+=std::max(0,std::max(suffix[mask],suffix[15^mask])-4);
    int triple=0;
    for(int mask:{7,11,13,14}) triple=std::max(triple,suffix[mask]);
    worstTriple=std::max(worstTriple,triple);
    worstRequired=std::max(worstRequired,required);
    if(required>6 || triple>20 || suffix[15]>268) ++failedMixture;
    Layers layers;
    for(unsigned s=0;s<256;++s) layers[__builtin_popcount(s)].push_back(suffix[completeFirstPairs[s]]);
    bool violated=false;
    for(int k=0;k<=8;++k) {
        std::sort(layers[k].begin(),layers[k].end(),std::greater<int>());
        int sum=0;
        for(size_t j=0;j<layers[k].size();++j) {
            sum+=layers[k][j]-canonical[k][j];
            if(sum>0) violated=true;
        }
    }
    if(violated) ++failedMajorization;
}
void search(int t, const Row &partners, const std::array<Mask,8> &seen, const State &counts) {
    ++visited[t];
    if (t==7) {
        checkBoundary();
        int total=0;
        for(int ways:counts) total+=ways;
        if(total>best) {best=total; example=path; ties=0;}
        if(total==best) ++ties;
        return;
    }
    // For each man mark the owners whose present women he can receive.
    std::array<Mask,8> possible{};
    for(int i=0;i<8;++i) for(int j=i+1;j<8;++j)
        if(!(seen[i]>>partners[j]&1) && !(seen[j]>>partners[i]&1)){
            possible[i]|=1u<<j; possible[j]|=1u<<i;
        }
    for(int r=0;r<(t==0?1:105);++r){
        const auto &p=rounds[r].partner;
        bool fits=true;
        for(int i=0;i<8 && fits;++i) fits=(possible[i]>>p[i])&1;
        if(!fits) continue;
        auto nextSeen=seen;
        Row next{};
        for(int i=0;i<8;++i){next[i]=partners[p[i]];nextSeen[i]|=1u<<next[i];}
        State nextCounts{};
        if(t==0) nextCounts.fill(1);
        else {
            const auto &pred=compatible[path[t-1]][r];
            for(int s=0;s<16;++s)
                for(unsigned b=pred[s];b;b&=b-1) nextCounts[s]+=counts[__builtin_ctz(b)];
        }
        path[t]=r;
        search(t+1,next,nextSeen,nextCounts);
    }
}
int main(){
    generate({},0,{});
    for(int a=0;a<105;++a) for(int b=0;b<105;++b) for(int i=0;i<16;++i)
        for(int j=0;j<16;++j) if(!(rounds[b].unions[i]&~rounds[a].unions[j]))
            compatible[a][b][i]|=1u<<j;
    Row id{};std::array<Mask,8> seen{};
    for(int i=0;i<8;++i){id[i]=i;seen[i]=1u<<i;}
    for(unsigned s=0;s<256;++s){
        int pairs=0; for(int i=0;i<4;++i) if((s&(3u<<(2*i)))==(3u<<(2*i))) pairs|=1<<i;
        completeFirstPairs[s]=pairs;
        int value=1;
        for(int j=0;j<2;++j){
            int sub=(pairs>>(2*j))&3;
            value*=sub==3?10:(sub==0?1:2);
        }
        if(s==255) value=268;
        canonical[__builtin_popcount(s)].push_back(value);
    }
    for(auto &layer:canonical) std::sort(layer.begin(),layer.end(),std::greater<int>());
    search(0,id,seen,{});
    std::cout<<"mixture failures "<<failedMixture<<" largest triple "<<worstTriple<<" largest required "<<worstRequired<<"\n";
    std::cout<<"violations of canonical boundary weak majorization "<<failedMajorization<<"\n";
    for (size_t i=0;i<visited.size();++i) std::cout << (i ? " " : "") << visited[i];
    std::cout<<"\nmax "<<best<<" ties "<<ties<<"\n";
    for (int t=0;t<7;++t) std::cout << (t ? " " : "") << example[t];
    std::cout<<"\n";
}
