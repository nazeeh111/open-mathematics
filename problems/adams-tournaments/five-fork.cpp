#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>
using Graph=std::array<unsigned,10>;
using Arcs=std::vector<std::pair<int,int>>;
// Terminals in order a0, a1, a2, b0, b1, y.
struct Run { unsigned in,out; };
using Pattern=std::array<Run,4>;
Graph graph(const Pattern& p,int k,int side,bool ring){
    Graph g=ring?Graph{18,36,9,35,14,21}:Graph{18,12,25,unsigned(side?33:49),unsigned(side?42:34),7};
    for(int j=0;j<k;++j){
        g[6+j]=p[j].out;
        for(int a=0;a<6;++a)if(p[j].in&(1u<<a))g[a]|=1u<<(6+j);
    }
    return g;
}
int count(const Graph& g,int k) {
    int ans=0;unsigned tokens=((1u<<k)-1)<<6;
    auto dfs=[&](auto&& self,int root,int last,unsigned free)->void{
        if((g[last]&(1u<<root)) && !(free&tokens))++ans;
        for(unsigned next=g[last]&free;next;next&=next-1){
            int w=__builtin_ctz(next);
            self(self,root,w,free^(1u<<w));
        }
    };
    if(k)dfs(dfs,6,6,((1u<<(6+k))-1)^64);
    else for(int a=0;a<6;++a)dfs(dfs,a,a,63 & ~((2u<<a)-1));
    return ans;
}
int totalChange(Graph g,int k,const Arcs& flips){
    int base=count(g,k),sum=0;
    for(auto [u,w]:flips){
        g[u]^=1u<<w;g[w]^=1u<<u;
        sum+=count(g,k)-base;
        g[u]^=1u<<w;g[w]^=1u<<u;
    }
    return sum;
}
int main(int argc,char** argv){
    bool ring=argc==2 && std::string_view(argv[1])=="--six-cycle";
    if(argc!=1 && !ring)return EXIT_FAILURE;
    const Arcs flips=ring?Arcs{{3,0},{3,1},{4,1},{4,2},{5,2},{5,0}}
                         :Arcs{{5,0},{5,1},{5,2},{3,0},{4,1}};
    std::vector<Run> types;
    for(int a=0;a<3;++a)for(unsigned o=0;o<8;++o)types.push_back({1u<<a,o|56});
    for(int b=3;b<6;++b)for(unsigned i=0;i<8;++i)types.push_back({(i<<3)|7,1u<<b});
    for(int a=0;a<3;++a)for(int b=3;b<6;++b)types.push_back({1u<<a,1u<<b});
    if(!ring)std::cout<<"b0_beats_b1 ";
    std::cout<<"runs elementary_patterns minimum_sum maximum_sum\n";
    for(int side=0;side<(ring?1:2);++side) for(int k=0;k<=4;++k){
        int patterns=0,minimum=std::numeric_limits<int>::max(),maximum=std::numeric_limits<int>::min();
        Pattern p{};
        auto generate=[&](auto&&self,int j,unsigned lo)->void{
            if(j==k){
                int sum=totalChange(graph(p,k,side,ring),k,flips);
                minimum=std::min(minimum,sum);
                maximum=std::max(maximum,sum);
                ++patterns;return;
            }
            for(unsigned i=lo;i<types.size();++i){p[j]=types[i];self(self,j+1,i);}
        };
        generate(generate,0,0);
        if(!ring)std::cout<<(1-side)<<' ';
        std::cout<<k<<' '<<patterns<<' '<<minimum<<' '<<maximum<<std::endl;
        if(maximum>0 || (k==(ring?1:0) && maximum>=0)) return EXIT_FAILURE;
    }
}
