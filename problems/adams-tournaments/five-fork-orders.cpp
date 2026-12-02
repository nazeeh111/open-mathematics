// Independent check by terminal permutations and positions of the exterior runs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>

struct Run { int in,out; };
struct Term { std::array<int,4> from{},to{}; int value=0; };
using Arcs=std::vector<std::pair<int,int>>;

std::vector<Term> skeletons(int k,bool b0First,bool ring,const Arcs& flips) {
    // Construct the core directly from its two shores and the exception list.
    std::array<int,6> arc{};
    for(int i=0;i<3;++i) {arc[i]|=56; arc[i]|=1<<((i+1)%3);}
    if(ring){
        for(int i=0;i<3;++i)arc[3+i]|=1<<(3+(i+2)%3);
    }else{
        arc[3]|=32;arc[4]|=32;
        if(b0First)arc[3]|=16;else arc[4]|=8;
    }
    for(auto [b,a]:flips){arc[a]^=1<<b;arc[b]|=1<<a;}
    std::vector<Term> terms;
    for(int h=std::max(2,k);h<=6;++h){
        std::array<int,6> v{0,1,2,3,4,5};
        do{
            if(!std::is_sorted(v.begin()+h,v.end()))continue;
            if(!k && (h<3 || v[0]!=*std::min_element(v.begin(),v.begin()+h)))continue;
            for(int gap=0;gap<(1<<h);++gap){
                if(__builtin_popcount(unsigned(gap))!=k || (k && !(gap&(1<<(h-1)))))continue;
                std::array<int,4> perm{0,1,2,3};
                do {
                    Term t;
                    int invalid=0,used=0,missing=-1,j=1;
                    for(int i=0;i<h;++i){
                        int a=v[i],b=v[(i+1)%h];
                        if(gap&(1<<i)){
                            int p=(i==h-1)?0:perm[j++];
                            t.from[p]=1<<a;t.to[p]=1<<b;
                        }else{
                            if(!(arc[a]&(1<<b))){
                                ++invalid;
                                for(unsigned e=0;e<flips.size();++e)if(flips[e]==std::make_pair(b,a))missing=e;
                            }
                            for(unsigned e=0;e<flips.size();++e)if(flips[e]==std::make_pair(a,b))used|=1<<e;
                        }
                    }
                    if(!invalid)t.value=-__builtin_popcount(unsigned(used));
                    if(invalid==1 && missing>=0 && !(used&(1<<missing)))t.value=1;
                    if(t.value)terms.push_back(t);
                }while(k>1 && std::next_permutation(perm.begin()+1,perm.begin()+k));
            }
        }while(std::next_permutation(v.begin(),v.end()));
    }
    return terms;
}

using Bits=std::vector<std::uint64_t>;
int main(int argc,char** argv){
    bool ring=argc==2 && std::string_view(argv[1])=="--six-cycle";
    if(argc!=1 && !ring)return 1;
    Arcs flips;
    if(ring){
        for(int i=0;i<3;++i){flips.emplace_back(3+i,i);flips.emplace_back(3+i,(i+1)%3);}
    }else flips={{5,0},{5,1},{5,2},{3,0},{4,1}};
    std::vector<Run> types;
    for(int a=0;a<3;++a)for(int o=0;o<8;++o)types.push_back({1<<a,o|56});
    for(int b=3;b<6;++b)for(int i=0;i<8;++i)types.push_back({(i<<3)|7,1<<b});
    for(int a=0;a<3;++a)for(int b=3;b<6;++b)types.push_back({1<<a,1<<b});
    if(!ring)std::cout<<"b0_beats_b1 ";
    std::cout<<"runs elementary_patterns minimum_sum maximum_sum\n";
    for(int side=0;side<(ring?1:2);++side)for(int k=0;k<=4;++k){
        bool orient=side==0;
        // Duplicate each loss once per exceptional arc used, so a bit contributes +1 or -1.
        std::vector<Term> units;
        for(auto t:skeletons(k,orient,ring,flips))for(int h=0;h<std::abs(t.value);++h)units.push_back(t);
        auto words=(units.size()+63)/64;
        Bits gains(words),alive(words);
        std::vector<std::vector<Bits>> ok(k,std::vector<Bits>(types.size(),Bits(words)));
        for(std::size_t i=0;i<units.size();++i){
            auto bit=std::uint64_t{1}<<(i%64);
            alive[i/64]|=bit;
            if(units[i].value>0)gains[i/64]|=bit;
            for(int j=0;j<k;++j)for(unsigned z=0;z<types.size();++z)
                if((units[i].from[j]&types[z].in) && (units[i].to[j]&types[z].out))ok[j][z][i/64]|=bit;
        }
        int low=std::numeric_limits<int>::max(),high=std::numeric_limits<int>::min(),patterns=0;
        auto branch=[&](auto&&self,int j,unsigned start,const Bits&remain)->void{
            if(j==k){
                int sum=0;
                for(size_t w=0;w<words;++w)sum+=2*__builtin_popcountll(remain[w]&gains[w])-__builtin_popcountll(remain[w]);
                low=std::min(low,sum);high=std::max(high,sum);++patterns;return;
            }
            Bits next(words);
            for(unsigned z=start;z<types.size();++z){
                for(size_t w=0;w<words;++w)next[w]=remain[w]&ok[j][z][w];
                self(self,j+1,z,next);
            }
        };
        branch(branch,0,0,alive);
        if(!ring)std::cout<<orient<<' ';
        std::cout<<k<<' '<<patterns<<' '<<low<<' '<<high<<std::endl;
        if(high>0 || (k==(ring?1:0) && high>=0))return 1;
    }
}
