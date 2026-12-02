// Upper bounds for no-return rotation histories on a prescribed set of allowed edges.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using Mask = unsigned;
using Graph = std::uint64_t;
using Row = std::array<int,8>;

Mask row(Graph g, int i) { return (g >> (8*i)) & 255; }
Graph place(Mask neighbors, int i) { return Graph(neighbors) << (8*i); }

Graph restrictTo(Graph graph, Mask vertices) {
    Graph result=0;
    for (int i=0;i<8;++i)
        if (vertices & (1u<<i)) result |= place(row(graph,i) & vertices,i);
    return result;
}

std::vector<Mask> components(Graph graph) {
    std::array<Mask,8> reach{};
    for (int i=0;i<8;++i) reach[i] = row(graph,i) | (1u<<i);
    for (int k=0;k<8;++k)
        for (int i=0;i<8;++i) if (reach[i] & (1u<<k)) reach[i] |= reach[k];
    std::vector<Mask> result;
    Mask todo=255;
    while (todo) {
        int i=__builtin_ctz(todo);
        Mask block=0;
        for (int j=0;j<8;++j)
            if ((reach[i] & (1u<<j)) && (reach[j] & (1u<<i))) block |= 1u<<j;
        todo &= ~block;
        if (block & (block-1)) result.push_back(block);
    }
    return result;
}

template<class Visitor>
void moves(Graph graph, Visitor visit) {
    std::array<int,8> cycle{};
    auto extend = [&](auto &&self, int depth, Mask used) -> void {
        int first=cycle[0], last=cycle[depth-1];
        Mask choices=row(graph,last);
        if (choices & (1u<<first)) {
            // Each man on the cycle receives the next man's previous partner.
            Graph next=0;
            for(int i=0;i<8;++i) {
                Mask neighbors=row(graph,i);
                Mask updated=neighbors & ~used;
                for(int j=0;j<depth;++j) {
                    int owner=cycle[j], source=cycle[(j+1)%depth];
                    if(owner!=i && (neighbors & (1u<<source))) updated |= 1u<<owner;
                }
                next |= place(updated,i);
            }
            visit(used,next);
        }
        choices &= ~used & (255u << first);
        while(choices) {
            int j=__builtin_ctz(choices);
            choices &= choices-1;
            cycle[depth]=j;
            self(self,depth+1,used | (1u<<j));
        }
    };
    for(int i=0;i<8;++i) if(row(graph,i)) {
        cycle[0]=i;
        extend(extend,1,1u<<i);
    }
}

std::unordered_map<Graph,int> cache;
int upper(Graph graph) {
    if (!graph) return 1;
    auto old=cache.find(graph);
    if (old!=cache.end()) return old->second;
    auto blocks=components(graph);
    if (blocks.size()!=1 || restrictTo(graph,blocks.front())!=graph) {
        int product=1;
        for (auto block:blocks) product *= upper(restrictTo(graph,block));
        return product;
    }

    int best=1;
    moves(graph,[&](Mask used,Graph next) {
        best=std::max(best,upper(next)+upper(restrictTo(graph,255^used)));
    });
    cache.emplace(graph,best);
    return best;
}


struct Endpoint {
    Row p, inverse;
    Graph graph=0;
    std::vector<std::array<int,256>> alternatives;
    std::array<int,256> bound;
};

std::vector<Endpoint> envelopes(const Row &neighbors) {
    std::vector<Endpoint> endpoints;
    Row p;
    std::iota(p.begin(),p.end(),0);
    do {
        bool valid=true;
        for(int i=0;i<8;++i) if(!(neighbors[i] & (1<<p[i]))) valid=false;
        if(!valid) continue;
        Graph graph=0;
        Endpoint end{p,{},{}};
        for(int i=0;i<8;++i) {
            end.inverse[p[i]]=i;
            for(int j=0;j<8;++j)
                if(i!=j && (neighbors[i] & (1<<p[j]))) graph |= place(1u<<j,i);
        }
        end.graph=graph;
        for(unsigned s=0;s<256;++s) end.bound[s]=upper(restrictTo(graph,s));
        endpoints.push_back(end);
    } while(std::next_permutation(p.begin(),p.end()));
    return endpoints;
}

void conditionFirstMove(Endpoint &end) {
    if(!end.alternatives.empty()) return;
    moves(end.graph,[&](Mask used,Graph next) {
        std::array<int,256> v;
        for(Mask s=0;s<256;++s) {
            int bound=upper(restrictTo(next,s&~used));
            if((s&used)==used) bound+=upper(restrictTo(next,s));
            v[s]=std::min(end.bound[s],bound);
        }
        end.alternatives.push_back(v);
    });
    if(end.alternatives.empty()) end.alternatives.push_back(end.bound);
}

struct JoinBound {
    int separate, conditional;
};
JoinBound join(Endpoint &before, Endpoint &after) {
    Mask todo=255;
    std::vector<Mask> unions{0};
    while(todo) {
        int first=__builtin_ctz(todo), i=first;
        Mask cycle=0;
        do {
            cycle |= 1u<<i;
            i=before.inverse[after.p[i]];
        } while(i!=first);
        todo ^= cycle;
        int size=unions.size();
        for(int j=0;j<size;++j) unions.push_back(unions[j] | cycle);
    }
    int total=0;
    for(Mask s:unions) total+=before.bound[s]*after.bound[255^s];
    if(total<=268) return {total,total};
    conditionFirstMove(before);
    conditionFirstMove(after);
    int best=0;
    for(const auto &a:before.alternatives) for(const auto &b:after.alternatives) {
        int value=0;
        for(Mask s:unions) value+=a[s]*b[255^s];
        best=std::max(best,value);
    }
    return {total,best};
}

int main() {
    int id=0;
    Row neighbors;
    while(std::cin>>neighbors[0]) {
        for(int i=1;i<8;++i) std::cin>>neighbors[i];
        auto left=envelopes(neighbors);
        for(int &r:neighbors) r^=255;
        auto right=envelopes(neighbors);
        int peak=0, conditional=0, unresolved=0, leftPeak=0, rightPeak=0;
        for(auto &a:left) {
            leftPeak=std::max(leftPeak,a.bound[255]);
            for(auto &b:right) {
                rightPeak=std::max(rightPeak,b.bound[255]);
                auto result=join(a,b);
                peak=std::max(peak,result.separate);
                conditional=std::max(conditional,result.conditional);
                unresolved+=result.conditional>268;
            }
        }
        std::cout<<++id<<" "<<left.size()<<" "<<right.size()<<" "<<leftPeak
                 <<" "<<rightPeak<<" "<<peak<<" "<<conditional<<" "<<unresolved<<std::endl;
        cache.clear();
    }
}
