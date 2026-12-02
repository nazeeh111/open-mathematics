// Emit distinct vectors of the four reversal changes for every terminal/run pattern.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

using Vec=std::array<int,4>;
const std::array<std::pair<int,int>,4> exceptional{{{4,0},{4,1},{4,2},{3,0}}};
struct Run {int in, out;};
struct Term {int k; std::array<int,3> in{},out{}; Vec value{};};
using Pattern=std::array<int,3>;
int main(int argc,char** argv) {
    int limit=argc==2?std::atoi(argv[1]):3;
    if(limit<0 || limit>3)return 2;
    // A cycle in the core visits a0,a1,a2,x,y with labels 0..4.
    std::array<int,5> arc{2,4|8,1|8,1|16,7};
    std::vector<Run> types;
    for(int i=1;i<=7;++i)for(int o=0;o<=7;++o)types.push_back({i,o|24});
    for(int i=0;i<=3;++i)for(int o=1;o<=3;++o)types.push_back({7|(i<<3),o<<3});
    for(int i=1;i<=7;++i)for(int o=1;o<=3;++o)types.push_back({i,o<<3});
    for(int k=0;k<=limit;++k){
        std::vector<Term> terms;
        // Enumerate terminal orders. For k>0 terminal segments start directly after token zero.
        for(int h=std::max(2,k);h<=5;++h) {
            std::array<int,5> order{0,1,2,3,4};
            do {
                if(!std::is_sorted(order.begin()+h,order.end()))continue;
                if(!k && (h<3 || order[0]!=*std::min_element(order.begin(),order.begin()+h)))continue;
                for(int cuts=0;cuts<(1<<h);++cuts){
                    if(__builtin_popcount(unsigned(cuts))!=k || (k && !(cuts&(1<<(h-1)))))continue;
                    std::array<int,3> seq{0,1,2};
                    do {
                        int errors=0,missing=-1,used=0,next=1;
                        Term term{}; term.k=k;
                        for(int z=0;z<h;++z){
                            int a=order[z],b=order[(z+1)%h];
                            if(cuts&(1<<z)){
                                int token=z+1==h?0:seq[next++];
                                term.in[token]=1<<a;term.out[token]=1<<b;
                            } else {
                                if(!(arc[a]&(1<<b))){
                                    ++errors;missing=-1;
                                    for(int e=0;e<4;++e)if(exceptional[e]==std::make_pair(b,a))missing=e;
                                }
                                for(int e=0;e<4;++e)if(exceptional[e]==std::make_pair(a,b))used|=1<<e;
                            }
                        }
                        if(!errors)for(int e=0;e<4;++e)term.value[e]=-((used>>e)&1);
                        if(errors==1 && missing>=0 && !(used&(1<<missing)))term.value[missing]=1;
                        if(term.value!=Vec{})terms.push_back(term);
                    }while(k>1 && std::next_permutation(seq.begin()+1,seq.begin()+k));
                }
            }while(std::next_permutation(order.begin(),order.end()));
        }
        std::map<Vec,Pattern> examples;
        Pattern p{};
        auto generate=[&](auto&& self,int i,int lower)->void{
            if(i<k){for(int t=lower;t<int(types.size());++t){p[i]=t;self(self,i+1,t);}return;}
            Vec v{};
            for(auto &term:terms){
                bool ok=true;
                for(int j=0;j<k;++j)if(!(term.in[j]&types[p[j]].in) || !(term.out[j]&types[p[j]].out)){ok=false;break;}
                if(ok)for(int e=0;e<4;++e)v[e]+=term.value[e];
            }
            examples.emplace(v,p);
        };
        generate(generate,0,0);
        for(auto &entry:examples){
            std::cout<<k;
            for(int j=0;j<k;++j)std::cout<<' '<<types[entry.second[j]].in<<' '<<types[entry.second[j]].out;
            for(int d:entry.first)std::cout<<' '<<d;
            std::cout<<'\n';
        }
    }
}
