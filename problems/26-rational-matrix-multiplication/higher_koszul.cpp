// Workspace helper for degree-three Koszul maps. The eight-term checker is
// included unchanged: its generic wedge routine supports m=7,p=3 already.
#define main eight_original_main
#include "eight_koszul.cpp"
#undef main

int main(int argc,char**argv) {
    if(argc!=5) {std::cerr<<"usage: higher census certificates survivors trials\n";return 1;}
    int size,trials=std::stoi(argv[4]);
    if(!(std::cin>>size)||size<2||size>14||trials<1) return 1;
    for(int r=0;r<48;++r) for(int a=0;a<3;++a) for(int i=0;i<16;++i)
        if(!(std::cin>>factors3[r][a][i]>>factors5[r][a][i])) return 1;
    std::ifstream census(argv[1]);std::ofstream cert(argv[2]),survivors(argv[3]);
    if(!census||!cert||!survivors)return 1;
    cert<<"# mask certified axis trial rank projection(7x16)\n";
    std::uint64_t total=0,unresolved=0;std::map<int,int> ranks;
    std::string line;
    while(std::getline(census,line)) {
        std::istringstream input(line);std::vector<int> subset;int r;
        while(input>>r)subset.push_back(r);
        if(int(subset.size())!=size || !std::is_sorted(subset.begin(),subset.end()) ||
           std::adjacent_find(subset.begin(),subset.end())!=subset.end() || subset.front()<0 || subset.back()>=48) return 2;
        std::uint64_t mask=0;for(int x:subset)mask|=std::uint64_t(1)<<x;
        std::array<std::vector<int>,3> coords;
        for(int a=0;a<3;++a)coords[a]=coordinates(subset,a);
        std::uint32_t state=std::uint32_t(mask)^std::uint32_t(mask>>32)^0x6a09e667u;
        if(!state)state=1;
        int best=-1,best_axis=-1,best_trial=-1;std::vector<Vector> witness;
        for(int t=0;t<trials;++t) {
            std::vector<Vector> projection(7);
            for(auto& row:projection)for(int& x:row)x=random_step(state)%5;
            int axis=t%3,score=koszul(subset,axis,3,projection,coords);
            if(score>best){best=score;best_axis=axis;best_trial=t;witness=projection;}
            if(best>20*(size-1))break;
        }
        bool passed=best>20*(size-1);++total;++ranks[best];
        cert<<mask<<' '<<int(passed)<<' '<<best_axis<<' '<<best_trial<<' '<<best;
        for(const auto& row:witness)for(int x:row)cert<<' '<<x;
        cert<<'\n';
        if(!passed){++unresolved;for(int x:subset)survivors<<x<<' ';survivors<<"# p3-rank "<<best<<'\n';}
    }
    std::cout<<"{\"subsets\":"<<total<<",\"unresolved\":"<<unresolved
             <<",\"degree\":3,\"projected_dimension\":7,\"term_rank_bound\":20,\"trials_limit\":"<<trials<<",\"ranks\":{";
    bool first=true;for(auto [rank,count]:ranks){if(!first)std::cout<<',';first=false;std::cout<<'\"'<<rank<<"\":"<<count;}
    std::cout<<"}}\n";
}
