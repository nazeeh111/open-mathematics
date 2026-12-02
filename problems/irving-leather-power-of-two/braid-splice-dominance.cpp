// Compare every added boundary vector with the old frontier.
#define main catalogEntry
#include "splice-catalog.cpp"
#undef main
#include <fstream>
#include <cmath>

std::set<Layers> readVectors(std::istream &input,int &records) {
    std::set<Layers> vectors;
    std::string tag;
    while(input>>tag) {
        std::vector<int> moves;
        if(tag=="history"){
            size_t length;input>>length;moves.resize(length);
            for(int &x:moves){input>>x;assert(0<x && x<256);}
        } else moves=history(tag);
        ++records;
        vectors.insert(sortedLayers(boundary(moves)));
        std::reverse(moves.begin(),moves.end());
        vectors.insert(sortedLayers(boundary(moves)));
    }
    return vectors;
}
int main(int argc,char **argv) {
    assert(argc==2);
    int oldCount=0,newCount=0;
    auto base=readVectors(std::cin,oldCount);
    std::ifstream stream(argv[1]); assert(stream);
    auto added=readVectors(stream,newCount);
    std::vector<Layers> frontier;
    for(const auto &a:base){
        if(std::any_of(frontier.begin(),frontier.end(),[&](const auto &b){return dominates(b,a);}))continue;
        frontier.erase(std::remove_if(frontier.begin(),frontier.end(),[&](const auto &b){return dominates(a,b);}),frontier.end());
        frontier.push_back(a);
    }
    int existing=0,covered=0;
    for(const auto &a:added){
        existing+=base.count(a);
        covered+=std::any_of(frontier.begin(),frontier.end(),[&](const auto &b){return dominates(b,a);});
    }
    std::cout<<"old_records "<<oldCount<<" old_vectors "<<base.size()<<" old_frontier "<<frontier.size()<<'\n'
             <<"braid_records "<<newCount<<" braid_vectors "<<added.size()<<" already_in_old_catalog "<<existing
             <<" dominated_by_old_frontier "<<covered<<'\n';
    auto merged=frontier;
    for(const auto &a:added) {
        if(std::any_of(merged.begin(),merged.end(),[&](const auto &b){return dominates(b,a);}))continue;
        merged.erase(std::remove_if(merged.begin(),merged.end(),[&](const auto &b){return dominates(a,b);}),merged.end());
        merged.push_back(a);
    }
    int retained=0;
    for(const auto &a:frontier)retained+=std::find(merged.begin(),merged.end(),a)!=merged.end();
    auto dot=[](const Layers &a,const Layers &b) {
        std::int64_t sum=0;
        for(int k=0;k<=8;++k)for(size_t j=0;j<a[k].size();++j) {
            std::int64_t term=std::int64_t(a[k][j])*b[8-k][j];sum+=term*term;
        }
        return sum;
    };
    std::int64_t fresh=0,upper=0;
    for(const auto &a:added)if(!base.count(a))for(const auto &b:merged)fresh=std::max(fresh,dot(a,b));
    for(const auto &a:merged)for(const auto &b:merged)upper=std::max(upper,dot(a,b));
    std::int64_t cap=std::sqrt(static_cast<long double>(fresh*upper));
    while((cap+1)*(cap+1)<=fresh*upper)++cap;
    while(cap*cap>fresh*upper)--cap;
    std::cout<<"retained_old_frontier "<<retained<<" merged_frontier "<<merged.size()
             <<" new_vector_pair_upper "<<fresh<<" mixed_splice_with_new_vector_upper "<<cap<<'\n';
    return 0;
}
