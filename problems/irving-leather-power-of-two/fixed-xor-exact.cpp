#include "fixed-xor-graph.hpp"
#include <set>
using namespace fixedxor;
using Weights=std::vector<std::pair<int,int>>;
struct Exact {
    Graph g;
    std::vector<int> dual;
    std::vector<Bound> envelope;
    std::vector<std::set<Weights>> seen;
    std::vector<int> trace;
    long long nodes=0, tested=0, reused=0;
    int incumbent=268;
    explicit Exact():dual(g.vertices.size()),envelope(g.vertices.size()),seen(g.vertices.size()) {
        envelope[0].fill(1);
        for (const auto &layer:g.layers) for (int v:layer) {
            Row p=g.vertices[v].matching;
            for (int &w:p) w^=7;
            dual[v]=g.lookup[Graph::code(p)];
            for (auto [w,x]:g.vertices[v].next)
                for (int s=0;s<256;++s) {
                    unsigned value=update(envelope[v],s,x);
                    assert(value<65536);
                    envelope[w][s]=std::max<unsigned>(envelope[w][s],value);
                }
        }
    }
    static Weights backward(const Weights &weights,int x) {
        std::array<int,256> output{};
        for (auto [s,w]:weights) {
            output[s&~x]+=w;
            if ((s&x)==x) output[s]+=w;
        }
        Weights v;
        for (int i=0;i<256;++i) if (output[i]) v.emplace_back(i,output[i]);
        return v;
    }
    void visit(int v,const Weights &weights) {
        // From a fixed vertex the objective for every prefix is determined by these weights.
        if (!seen[v].insert(weights).second) {++reused; return;}
        ++nodes;
        if (nodes%100000==0) std::cerr<<"expanded "<<nodes<<" edges "<<tested<<" height "<<g.vertices[v].height<<std::endl;
        if (!v) {
            int answer=0; for(auto [s,w]:weights) answer+=w;
            if (answer>incumbent) {
                incumbent=answer;
                std::cout<<"improved "<<answer<<" reversed_trace";
                for (int i:trace) std::cout<<" "<<i;
                std::cout<<std::endl;
            }
            return;
        }
        struct Option {int bound,vertex, support;};
        std::vector<Option> options;
        for (const auto [rev,x]:g.vertices[dual[v]].next) {
            int u=dual[rev], bound=0;
            for (auto [s,w]:weights) bound+=w*update(envelope[u],s,x);
            ++tested;
            if (bound>incumbent) options.push_back({bound,u,x});
        }
        std::sort(options.begin(),options.end(),[](auto a,auto b){return a.bound>b.bound;});
        for (const auto &o:options) if (o.bound>incumbent) {
            trace.push_back(o.vertex);
            visit(o.vertex,backward(weights,o.support));
            trace.pop_back();
        }
    }
};

int main() {
    Exact problem;
    int last=problem.g.vertices.size()-1;
    problem.trace.push_back(last);
    problem.visit(last,{{255,1}});
    std::cout<<"maximum "<<problem.incumbent<<" nodes "<<problem.nodes<<" tested "<<problem.tested
             <<" reused "<<problem.reused<<"\n";
}
