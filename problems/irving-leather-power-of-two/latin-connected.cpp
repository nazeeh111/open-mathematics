// Reuse the audited partition and half-profile machinery, leaving its CLI intact.
#define main latinHalfEntry
#include "latin-half.cpp"
#undef main
#include <fstream>

struct InputGraph { int id, bound; Mask graph; };

std::array<int,4> recover(const Side &side,int end,int middle,const Signature &signature) {
    const Mask endpoint=side.factors[end].edges;
    for (int c=0;c<(int)side.factors.size();++c) {
        auto &last=side.factors[c];
        if (last.edges & endpoint) continue;
        for (int b=0;b<(int)side.factors.size();++b) {
            auto &second=side.factors[b];
            if (second.edges & (endpoint|last.edges)) continue;
            for (int a=0;a<(int)side.factors.size();++a) {
                auto &first=side.factors[a];
                if (first.edges & (second.edges|last.edges|endpoint)) continue;
                HalfCount h=transform(partitionOf(first,second),partitionOf(second,last),
                                      partitionOf(last,side.factors[end]));
                const auto &subsets=partitions[middle].unite;
                bool same=true;
                for (int t=0;t<(int)subsets.size();++t)
                    same &= h.get(subsets[t]) == signature[t];
                if (same) return {a,b,c,end};
            }
        }
    }
    std::abort();
}

int main() {
    std::ifstream graphs("latin-half-graphs.txt"), bounds("latin-half-results.txt");
    std::vector<InputGraph> inputs;
    int id, leftCount, rightCount, bound, refined, oldRecord;
    while (bounds>>id>>leftCount>>rightCount>>bound>>refined>>oldRecord) {
        Mask graph=0;
        for (int i=0;i<8;++i) { int row; graphs>>row; graph |= Mask(row)<<(8*i); }
        if (id!=1) inputs.push_back({id,bound,graph});
    }
    assert(inputs.size()==193);
    std::sort(inputs.begin(),inputs.end(),[](auto x,auto y){return x.bound>y.bound;});
    int record=0, attaining=0, checked=0;
    std::array<Row,8> witness;
    for (auto input:inputs) {
        if (input.bound<=record) break;
        ++checked;
        Side left(input.graph),right(~input.graph);
        for (int i=0;i<(int)left.factors.size();++i)
            for (int j=0;j<(int)right.factors.size();++j) {
                int k=partitionOf(left.factors[i],right.factors[j]);
                auto sets=partitions[k].unite;
                int all=sets.size()-1;
                auto &a=left.ends[i], &b=right.ends[j];
                int bound=0;
                for (int s:sets) bound+=a.upper[s]*b.upper[255^s];
                if (bound<=record) continue;
                for (auto &x:a.frontier(k)) for (auto &y:b.frontier(k)) {
                    int value=0;
                    for (int t=0;t<=all;++t) value+=x[t]*y[t^all];
                    if (value<=record) continue;
                    record=value; attaining=input.id;
                    auto first=recover(left,i,k,x), last=recover(right,j,k,y);
                    for (int t=0;t<4;++t) {
                        witness[t]=left.factors[first[t]].p;
                        witness[7-t]=right.factors[last[t]].p;
                    }
                }
            }
        std::cout<<"graph "<<input.id<<" upper "<<input.bound<<" running_max "<<record<<"\n";
    }
    std::cout<<"checked "<<checked<<" valid_graphs "<<inputs.size()<<" best_graph "<<attaining
             <<" maximum "<<record<<"\n";
    for (const auto &r:witness) {
        for (int x:r) std::cout<<x;
        std::cout<<"\n";
    }
}
