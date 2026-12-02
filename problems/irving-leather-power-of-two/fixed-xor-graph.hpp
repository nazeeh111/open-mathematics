#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

namespace fixedxor {
using Row=std::array<int,8>;
using Bound=std::array<unsigned short,256>;
struct Edge {int to, support;};
struct Vertex { Row matching; int height; std::vector<Edge> next; };

struct Graph {
    std::vector<Vertex> vertices;
    std::array<std::vector<int>,57> layers;
    std::vector<int> lookup;
    Graph():lookup(1<<24,-1) {
        Row p{0,1,2,3,4,5,6,7};
        do {
            int h=0;
            for (int i=0;i<8;++i) h+=p[i]^i;
            int id=vertices.size();
            vertices.push_back({p,h,{}}); layers[h].push_back(id); lookup[code(p)]=id;
        } while (std::next_permutation(p.begin(),p.end()));
        for (auto &v:vertices) {
            Row available{};
            for (int i=0;i<8;++i) for (int j=0;j<8;++j)
                if ((i^v.matching[j])>(i^v.matching[i])) available[i]|=1<<j;
            for (int first=0;first<7;++first)
                cycles(v,available,first,first,1<<first,code(v.matching));
        }
    }
    static int code(const Row &p) {
        int bits=0;
        for (int i=0;i<8;++i) bits|=p[i]<<(3*i);
        return bits;
    }
    void cycles(Vertex &v,const Row &available,int first,int last,int visited,int code) {
        if (available[last]&(1<<first)) {
            int final=code^((v.matching[last]^v.matching[first])<<(3*last));
            int id=lookup[final]; assert(id>=0);
            v.next.push_back({id,visited});
        }
        int choices=available[last] & ~visited & ~((2<<first)-1);
        while (choices) {
            int j=__builtin_ctz((unsigned)choices); choices&=choices-1;
            int next=code^((v.matching[last]^v.matching[j])<<(3*last));
            cycles(v,available,first,j,visited|(1<<j),next);
        }
    }
};

inline unsigned update(const Bound &source,int s,int x) {
    return source[s&~x]+((s&x)==x ? source[s] : 0u);
}
}
