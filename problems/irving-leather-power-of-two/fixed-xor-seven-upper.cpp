#define main sevenEntry
#include "fixed-xor-seven.cpp"
#undef main
int main(int argc,char **argv) {
    Seven search(argc>1?std::atoll(argv[1]):75000,false);
    for (int threshold:{416,352,320,304,296,288,284,280,276,272,268}) {
        search.best=threshold; search.complete=true; search.nodes=search.checked=search.done=0;
        search.seen.clear(); search.seen.resize(search.matchings.size());
        search.path.clear(); search.witness.clear();
        for(int v:search.ends) {
            if(search.envelope[v][255]>search.best) {
                search.path={v};
                search.search(v,1<<search.matchings[v][0],{{255,1}});
            }
            if(!search.complete) break;
            ++search.done;
        }
        std::cout<<"threshold "<<threshold<<" complete "<<search.complete<<" endpoints "<<search.done
                 <<" nodes "<<search.nodes<<" checks "<<search.checked<<" final_threshold "<<search.best<<std::endl;
        if(!search.complete || !search.witness.empty()) break;
    }
    return 0;
}
