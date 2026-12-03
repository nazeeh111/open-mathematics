// Binary error syndromes and exact mod-two occupancies of the pair quotients.
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <stdexcept>
using Bits = std::uint64_t;
int main(){
    // Feasible 34-word occupancy counts for the binary relaxation.
    constexpr std::array<int,64> occupancy = {
        1,0,0,0,1,0,0,2,2,1,0,0,0,1,0,0,
        1,1,1,1,0,0,0,0,0,0,2,2,0,0,1,0,
        0,1,1,0,0,0,3,0,0,1,0,1,1,0,0,1,
        1,0,0,0,1,2,0,0,0,0,0,0,1,1,0,2
    };
    int total=0;
    for(int count:occupancy)total+=count;
    if(total!=34)throw std::runtime_error("bad control weight");
    std::map<std::pair<int,bool>,int> hist;
    for(int g=0;g<(1<<15);++g){
        std::array<int,6> adj{};
        int k=0;
        for(int i=0;i<6;++i)for(int j=i+1;j<6;++j,++k)if(g>>k&1){adj[i]|=1<<j;adj[j]|=1<<i;}
        bool pure=true,consistent=true;
        std::array<Bits,64> piv{};
        std::array<int,64> rhs{};
        int rank=0;
        for(int i=0;i<6 && pure;++i)for(int j=i+1;j<6 && pure;++j){
            Bits image=0;
            for(int e=0;e<16;++e){
                int v=((e&1)?1<<i:0)^((e&2)?1<<j:0)^((e&4)?adj[i]:0)^((e&8)?adj[j]:0);
                image |= Bits(1)<<v;
            }
            if(__builtin_popcountll(image)!=16){pure=false;break;}
            Bits covered=0;
            for(int t=0;t<64;++t)if(!(covered>>t&1)){
                Bits row=0;
                for(int v=0;v<64;++v)if(image>>v&1)row|=Bits(1)<<(v^t);
                covered|=row;
                if(g==1880){
                    int size=0;
                    for(int x=0;x<64;++x)if(row>>x&1)size+=occupancy[x];
                    if(size>9)throw std::runtime_error("bad control coset");
                }
                int b=1;
                while(row){
                    int a=__builtin_ctzll(row);
                    if(!piv[a]){piv[a]=row;rhs[a]=b;++rank;break;}
                    row^=piv[a];b^=rhs[a];
                }
                if(!row && b)consistent=false;
            }
        }
        if(g==1880 && !pure)throw std::runtime_error("control seed");
        if(pure)++hist[{rank,consistent}];
    }
    if(hist.size()!=1 || hist[{16,false}]!=5712)throw std::runtime_error("unexpected parity profile");
    for(auto [r,n]:hist)std::printf("rank %d consistent %d graphs %d\n",r.first,r.second,n);
}
