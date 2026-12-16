// Recompute the earlier regular thirteen-vertex certificate using disjoint
// path insertion, independently of its two weighted subset recurrences.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#define main marked_main
#include "thirteen.cpp"
#undef main
#define REGULAR_COMPLETION_LIBRARY
#include "regular-completion.cpp"

int main() {
    static Tree table;
    std::array<Record,6> records;
    auto record=[&](const Rows& g,int k) {
        auto P=table.add(g[10]);
        std::vector<std::pair<int,int>> weights;
        for(int i=0;i<11;i++) {
            int score=pop(g[i]);
            assert(score>=4 && score<=6);
            if(score!=5)continue;
            int w=0;
            for(int j=0;j<11;j++) {
                int m=pop(g[j])-4;
                w+=P[i][j]*(2-m)+P[j][i]*m;
            }
            weights.emplace_back(w,i);
        }
        assert(int(weights.size())==11-2*k);
        std::sort(weights.rbegin(),weights.rend());
        unsigned chosen=0;
        int twice=0;
        for(int j=0;j<11-2*k;j++) {
            auto [w,i]=weights[j];
            if(j<5-k)chosen|=1u<<i,twice+=w;
            else twice-=w;
        }
        assert(twice%2==0);
        auto& r=records[k];
        ++r.cases;
        if(twice/2>r.peak || (twice/2==r.peak && g<r.rows))
            r.peak=twice/2,r.rows=g,r.choices=chosen;
    };
    H prev{};
    bool first=true;
    for(const auto& c:almostRegular()) {
        H h{};
        for(int j=0;j<9;j++)h[j]=c.g[j]&511;
        if(first || h!=prev) {
            table.prepare(h);
            prev=h;first=false;
        }
        table.make(c.g[9]&511);
        record(c.g,c.family);
    }
    for(const auto& parent:nineBases(2,6)) {
        unsigned last=512;
        twoLow(parent,2,5,[&](const Rows& g,int k,int) {
            if(last==512) {
                H h{};
                std::copy(parent.begin(),parent.end(),h.begin());
                table.prepare(h);
            }
            if((g[9]&511)!=last)table.make(last=g[9]&511);
            record(g,k);
        });
    }
    for(int i=0;i<=5;i++) {
        const auto& r=records[i];
        std::cout<<"exception_pairs "<<i<<" base_encodings "<<r.cases
                 <<" peak_change "<<r.peak<<" shortcut_mask "<<r.choices<<" rows";
        for(auto v:r.rows)std::cout<<' '<<v;
        std::cout<<std::endl;
    }
}
