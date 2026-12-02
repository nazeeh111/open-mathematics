#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

using Row=std::array<int,8>;
using Schedule=std::array<Row,8>;
using Quarter=std::array<int,4>;
using Segment=std::array<Quarter,4>;
using Half=std::array<Row,4>;
using Values=std::array<int,16>;

std::vector<Segment> quadrants() {
    Quarter id{0,1,2,3}, p=id;
    std::vector<Quarter> remaining;
    do {
        bool deranged=true;
        for (int i=0;i<4;++i) deranged &= p[i]!=i;
        if (deranged) remaining.push_back(p);
    } while (std::next_permutation(p.begin(),p.end()));
    std::vector<Segment> out;
    for (auto a:remaining) for (auto b:remaining) for (auto c:remaining) {
        bool distinct=true;
        for (int i=0;i<4;++i) distinct &= a[i]!=b[i] && a[i]!=c[i] && b[i]!=c[i];
        if (distinct) out.push_back({a,b,c,id});
    }
    assert(out.size()==24);
    return out;
}

std::vector<int> unions(const Row &a,const Row &b) {
    Row inv; for (int m=0;m<8;++m) inv[a[m]]=m;
    int unseen=255;
    std::vector<int> out{0};
    while (unseen) {
        int m=__builtin_ctz((unsigned)unseen), block=0;
        while (!((1<<m)&block)) {block|=1<<m; m=inv[b[m]];}
        unseen ^= block;
        int n=out.size();
        for (int i=0;i<n;++i) out.push_back(out[i]|block);
    }
    return out;
}

struct Choice { Half rounds; Values signature{}; };
std::vector<Choice> halves(const Row &anchor,const std::vector<int> &central) {
    std::vector<Choice> out;
    const auto quarters=quadrants();
    for (auto &a:quarters) for (auto &b:quarters) {
        Choice h;
        for (int t=0;t<4;++t) for (int i=0;i<4;++i) {
            h.rounds[t][i]=anchor[a[t][i]];
            h.rounds[t][4+i]=anchor[4+b[t][i]];
        }
        std::array<int,256> counts; counts.fill(1);
        for (int t=1;t<4;++t) {
            auto allowed=unions(h.rounds[t-1],h.rounds[t]);
            std::array<int,256> next{};
            for (int s=0;s<256;++s) for (int u:allowed)
                if ((u&~s)==0) next[s]+=counts[u];
            counts=next;
        }
        for (int i=0;i<(int)central.size();++i) h.signature[i]=counts[central[i]];
        out.push_back(h);
    }
    return out;
}

Schedule canonical(const Schedule &s) {
    Row inverse;
    for (int i=0;i<8;++i) inverse[s[0][i]]=i;
    Schedule best; for (auto &row:best) row.fill(8);
    for (int root=0;root<8;++root) {
        Row ids, vertices; ids.fill(-1); ids[root]=0; vertices[0]=root;
        int seen=1;
        for (int i=0;i<seen;++i) for (auto &r:s) {
            int dst=inverse[r[vertices[i]]];
            if (ids[dst]<0) {ids[dst]=seen; vertices[seen++]=dst;}
        }
        assert(seen==8);
        Schedule normalized;
        for (int t=0;t<8;++t) for (int i=0;i<8;++i)
            normalized[t][i]=ids[inverse[s[t][vertices[i]]]];
        best=std::min(best,normalized);
    }
    return best;
}

int main() {
    Row id; std::iota(id.begin(),id.end(),0);
    // Representatives of the five conjugacy classes in S4.
    std::vector<Quarter> types{{0,1,2,3},{1,0,2,3},{1,0,3,2},{1,2,0,3},{1,2,3,0}};
    std::map<int,std::set<Schedule>> classes;
    int checked=0;
    for (const auto &p:types) {
        Row q;
        for (int i=0;i<4;++i) {q[i]=4+i; q[4+i]=p[i];}
        auto central=unions(id,q);
        int all=central.size()-1, peak=0, high=0;
        auto left=halves(id,central), right=halves(q,central);
        for (const auto &a:left) for (const auto &b:right) {
            ++checked;
            int value=0;
            for (int i=0;i<=all;++i) value+=a.signature[i]*b.signature[all^i];
            peak=std::max(peak,value);
            if (value<=250) continue;
            ++high;
            Schedule full;
            for (int t=0;t<4;++t) {full[t]=a.rounds[t]; full[7-t]=b.rounds[t];}
            classes[value].insert(canonical(full));
        }
        std::cout<<"type "; for(int x:p) std::cout<<x;
        std::cout<<" peak "<<peak<<" normalized_above_250 "<<high<<'\n';
    }
    std::cout<<"normalized_tables "<<checked<<'\n';
    for (const auto &[value,schedules]:classes) {
        std::cout<<"count "<<value<<" classes "<<schedules.size()<<'\n';
        for (const auto &s:schedules) {
            std::cout<<"schedule";
            for (const Row &r:s) {std::cout<<' '; for (int x:r) std::cout<<x;}
            std::cout<<'\n';
        }
    }
}
