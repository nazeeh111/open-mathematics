#include "fixed-xor-graph.hpp"
using namespace fixedxor;
int main() {
    Graph graph;
    std::vector<Bound> upper(graph.vertices.size());
    upper[0].fill(1);
    long long edges=0;
    for (const auto &layer:graph.layers) for (int u:layer) {
        const auto &v=graph.vertices[u];
        for (auto [w,x]:v.next) {
            ++edges;
            for (int s=0;s<256;++s) {
                unsigned bound=update(upper[u],s,x);
                assert(bound<65536);
                upper[w][s]=std::max<unsigned>(upper[w][s],bound);
            }
        }
    }
    std::cout<<"vertices "<<graph.vertices.size()<<" edges "<<edges<<" upper "<<upper.back()[255]<<"\n";
}
