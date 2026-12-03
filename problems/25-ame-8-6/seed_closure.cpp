// Independent error-span test for the fixed alternative binary-code seed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int q=2187, dimension=128*q;
using Vector=std::array<int,7>;
using Graph=std::array<Vector,7>;
constexpr std::array<int,6> generators{843,2213,6034,3353,425,6387};
constexpr int logical_z=7160, logical_x=11948, selector=1004;
int mod(int n,int p){const int v=n%p;return v<0?v+p:v;}
int pc(int n){return __builtin_popcount(unsigned(n));}
int bracket(int a,int b){return (pc((a&127)&(b>>7))+pc((b&127)&(a>>7)))&1;}
int encode(const Vector& v){int x=0;for(int i=6;i>=0;--i)x=3*x+v[i];return x;}
Vector decode(int n){Vector v{};for(auto& x:v){x=n%3;n/=3;}return v;}
int add(int a,int b){auto x=decode(a),y=decode(b);for(int i=0;i<7;++i)x[i]=(x[i]+y[i])%3;return encode(x);}

Graph graph(const char* filename){
    std::ifstream stream(filename);
    std::string line;
    while(std::getline(stream,line)){
        if(line.rfind("0 0 ",0)!=0)continue;
        Graph g{},ordered{};
        int pos=4;
        for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)g[i][j]=g[j][i]=line.at(pos++)-'0';
        const Vector order{1,2,6,3,4,5,0};
        for(int i=0;i<7;++i)for(int j=0;j<7;++j)ordered[i][j]=g[order[i]][order[j]];
        return ordered;
    }
    throw std::runtime_error("missing graph");
}

struct Error{int binary,ternary,turn,shift,physical;};
std::array<std::array<Error,36>,7> local_errors(const Graph& g){
    std::array<std::array<Error,36>,7> result{};
    const auto c=decode(selector);
    int power=1;
    for(int site=0;site<7;++site,power*=3){
        for(int u=0;u<2;++u)for(int v=0;v<2;++v)
        for(int x=0;x<3;++x)for(int z=0;z<3;++z){
            int binary_pauli=(u<<site)|(v<<(site+7)), syndrome=0;
            for(int j=0;j<6;++j)syndrome|=bracket(binary_pauli,generators[j])<<j;
            syndrome|=bracket(binary_pauli,logical_z)<<6;
            Vector t{};
            for(int j=0;j<7;++j)t[j]=mod((j==site?z:0)-x*g[j][site],3);
            result[site][18*u+9*v+3*x+z]={syndrome,encode(t),
                mod(3*bracket(binary_pauli,logical_x)-2*c[site]*x,6),power*x,binary_pauli};
        }
    }
    return result;
}

int main(int argc,char** argv){
    if(argc!=2)throw std::runtime_error("expected graph catalogue path");
    const auto actions=local_errors(graph(argv[1]));
    std::vector<uint8_t> phases(dimension);
    for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)
    for(auto a:actions[i])for(auto b:actions[j]){
        const int head=add(a.ternary,b.ternary);
        for(auto c:actions[k]){
            int index=(a.binary^b.binary^c.binary)*q+add(head,c.ternary);
            phases[index]|=1<<mod(a.turn+b.turn+c.turn,6);
        }
    }
    std::vector<bool> visited(dimension);
    int nullity=0, fully_cyclic=0;
    std::vector<int> isolated;
    std::array<int,7> free_components{};
    for(int start=0;start<dimension;++start){
        if(visited[start])continue;
        std::array<int,6> cycle{}, nodes{};
        int node=start;
        for(int i=0;i<6;++i){
            nodes[i]=node; cycle[i]=phases[node];visited[node]=true;
            node=((node/q)^64)*q+add(node%q,selector);
        }
        if(node!=start)throw std::runtime_error("unexpected orbit");
        const auto missing=std::find(cycle.begin(),cycle.end(),0);
        if(missing==cycle.end()){
            ++fully_cyclic;
            int phase=0;
            for(int edge:cycle){
                if(pc(edge)!=1){phase=-1;break;}
                phase+=__builtin_ctz(unsigned(edge));
            }
            if(phase>=0 && phase%6==0){++nullity;++free_components[6];}
            continue;
        }
        const int begin=int(missing-cycle.begin())+1;
        bool consistent=true;
        int length=1;
        for(int i=0;i<6;++i){
            const auto edge=cycle[(begin+i)%6];
            if(edge==0){
                if(consistent){++nullity;++free_components[length];
                    if(length==1) isolated.push_back(nodes[(begin+i)%6]);
                }
                consistent=true;length=1;
            }else{
                consistent&=pc(edge)==1;
                ++length;
            }
        }
    }

    if(nullity!=4 || isolated.size()!=4)throw std::runtime_error("unexpected complement");
    if(isolated!=std::vector<int>{67*q+1104,3*q+2099,67*q+2172,3*q+179})
        throw std::runtime_error("unexpected isolated labels");
    std::cout<<"isolated vectors";
    for(int v:isolated)std::cout<<" ("<<v/q<<","<<v%q<<")";
    std::cout<<"\n";
    const int reverse=add(selector,selector);
    bool binary_balance=false;
    std::array<int,1<<16> patterns{};
    for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)
    for(auto a:actions[i])for(auto b:actions[j]){
        int head=add(a.ternary,b.ternary);
        for(auto c:actions[k]){
            int binary=a.binary^b.binary^c.binary, trit=add(head,c.ternary);
            if(binary==64 && (trit==selector || trit==reverse))
                throw std::runtime_error("unexpected self error of the initial seed");
            if(binary==0 && trit==0){
                if(a.shift+b.shift+c.shift)
                    throw std::runtime_error("unexpected low-weight ternary stabilizer");
                if((a.turn+b.turn+c.turn)&1)
                    binary_balance=true;
                else if(a.physical^b.physical^c.physical)
                    throw std::runtime_error("unexpected low-weight binary stabilizer");
                continue;
            }

            int count=0,mask=0, sources[4];
            for(int u=0;u<int(isolated.size());++u)for(int v=0;v<int(isolated.size());++v)
                if(((isolated[u]/q)^binary)==isolated[v]/q && add(isolated[u]%q,trit)==isolated[v]%q){
                    sources[count++]=u;
                    mask|=1<<(4*u+v);
                }
            if(count!=0 && count!=2)throw std::runtime_error("unexpected transition arity");
            if(count==2){
                auto t1=decode(isolated[sources[0]]%q),t2=decode(isolated[sources[1]]%q);
                auto x=decode(a.shift+b.shift+c.shift);
                int exponent=0;
                for(int i=0;i<7;++i)exponent-=2*x[i]*(t2[i]-t1[i]);
                if(isolated[sources[0]]/q!=isolated[sources[1]]/q)
                    exponent+=3*((a.turn+b.turn+c.turn)&1);
                patterns[mask]|=1<<mod(exponent,6);
            }
        }
    }
    constexpr int forwards=(1<<(4*0+2))|(1<<(4*1+3));
    constexpr int backwards=(1<<(4*2+0))|(1<<(4*3+1));
    if(!binary_balance || patterns[forwards]!=63 || patterns[backwards]!=63 ||
       std::count_if(patterns.begin(),patterns.end(),[](int mask){return mask!=0;})!=2)
        throw std::runtime_error("unexpected compressed error space");
    std::cout<<"binary balance "<<binary_balance<<"\n";
    for(int p=0;p<int(patterns.size());++p)if(patterns[p]){
        std::cout<<"transition";
        for(int j=0;j<16;++j) if((p>>j)&1) std::cout<<" "<<j/4<<"->"<<j%4;
        std::cout<<"; relative phase mask "<<patterns[p]<<"\n";
    }
    std::cout<<"error span "<<dimension-nullity<<" of "<<dimension<<"\n";
    std::cout<<"complete six cycles "<<fully_cyclic<<"\n";
    for(int i=1;i<=6;++i)if(free_components[i])
        std::cout<<"free components of size "<<i<<": "<<free_components[i]<<"\n";
}
