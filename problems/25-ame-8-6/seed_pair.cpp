// Sufficient exact low-weight error-span test for distinct ternary graph bases.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int q=2187, cells=q*128, gen[3]={29,39,78};
using Label=std::array<int,7>;
using Edges=std::array<uint8_t,9>;
int weight(int x){return __builtin_popcount(unsigned(x));}
int mod3(int x){return (x%3+3)%3;}
int encode(const Label& v){int n=0;for(int i=6;i>=0;--i)n=3*n+v[i];return n;}
int add(int a,int b){int n=0,p=1;for(int i=0;i<7;++i){n+=p*((a%3+b%3)%3);a/=3;b/=3;p*=3;}return n;}
int multiply(Label h,int a){for(int& x:h)x=mod3(x*a);return encode(h);}
int digit(int n,int p){while(p--)n/=3;return n%3;}
struct Shift{int bit,trit,parity,coordinate;};

struct Audit{
    Label h{};
    int slope,pivot;
    std::array<int,q> base{}, index{};
    std::vector<Edges> edges=std::vector<Edges>(cells);
    explicit Audit(int tau,const Label& h0,const std::array<Label,7>& g):h(h0),slope(tau){
        pivot=0;while(!h[pivot])++pivot;
        if(h[pivot]!=1)throw std::runtime_error("non-normalized h");
        const int shifts[3]={0,multiply(h,-1),multiply(h,-2)};
        for(int t=0;t<q;++t){index[t]=digit(t,pivot);base[t]=add(t,shifts[index[t]]);}
        std::array<int,128> binary{};
        std::vector<int> code{0};
        for(int v:gen){auto copy=code;for(int x:copy)code.push_back(x^v);}
        std::array<bool,128> seen{};
        for(int x:code)seen[x]=true;
        for(int v:{127,1,2,4,8,16,32,64}){
            if(seen[v])continue;
            int label=int(code.size()/8);
            auto copy=code;
            for(int x:copy){seen[x^v]=true;binary[x^v]=binary[x]^label;code.push_back(x^v);}
        }
        if(binary[127]!=1 || code.size()!=128)throw std::runtime_error("invalid binary section");
        std::array<std::array<Shift,36>,7> actions{};
        for(int i=0;i<7;++i)for(int u=0;u<2;++u)for(int v=0;v<2;++v)
        for(int a=0;a<3;++a)for(int b=0;b<3;++b){
            int z=0;for(int j=0;j<3;++j)z|=(v*((gen[j]>>i)&1))<<j;
            Label e{};
            for(int j=0;j<7;++j)e[j]=mod3((i==j?b:0)-a*g[j][i]);
            actions[i][18*u+9*v+3*a+b]={8*binary[u<<i]+z,encode(e),v,mod3(-slope*h[i]*a)};
        }
        for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)
        for(auto a:actions[i])for(auto b:actions[j]){
            const int base_trit=add(a.trit,b.trit);
            for(auto d:actions[k]){
                const int old=add(base_trit,d.trit);
                const int coordinate=index[old];
                const int other=mod3(coordinate+a.coordinate+b.coordinate+d.coordinate);
                const int cell=q*(a.bit^b.bit^d.bit)+base[old];
                edges[cell][3*coordinate+other]|=1<<(a.parity^b.parity^d.parity);
            }
        }
    }
    int test(int c)const{
        if(index[c]!=0 || c==0)throw std::runtime_error("invalid selector section");
        std::array<int,q> next{};
        for(int t=0;t<q;++t)next[t]=add(t,c);
        std::vector<uint8_t> reached(cells);
        int spanned=0;
        for(int b=0;b<128;++b)for(int t=0;t<q;++t){
            if(index[t] || reached[q*b+t])continue;
            int ids[6];int bit=b,trit=t;
            for(int k=0;k<6;++k){ids[k]=q*bit+trit;reached[ids[k]]=1;bit^=8;trit=next[trit];}
            if(bit!=b || trit!=t)throw std::runtime_error("invalid cell cycle");
            unsigned known[6]={};
            bool changes=true;
            while(changes){
                changes=false;
                for(int k=0;k<6;++k){
                    const int nk=(k+1)%6;
                    for(int i=0;i<3;++i)for(int j=0;j<3;++j){
                        const auto type=edges[ids[k]][3*i+j];
                        if(!type)continue;
                        const unsigned left=1u<<i,right=8u<<j;
                        if(type==3 || (known[k]&left) || (known[nk]&right)){
                            changes|=!(known[k]&left) || !(known[nk]&right);
                            known[k]|=left;
                            known[nk]|=right;
                        }
                    }
                    if(known[k]!=63 && weight(known[k])>=3){known[k]=63;changes=true;}
                }
            }
            for(auto mask:known)spanned+=std::min(3,weight(mask));
        }
        return spanned;
    }
};

int main(){
    int cls,place,tau,placements=0,total=0;
    while(std::cin>>cls>>place>>tau){
        Label h;
        std::array<Label,7> g;
        for(int& x:h)std::cin>>x;
        for(auto& row:g)for(int& x:row)std::cin>>x;
        Audit audit(tau,h,g);
        ++placements;
        int count,c,full=0,min_dim=cells;
        std::cin>>count;
        if(count!=32)throw std::runtime_error("incorrect selector count");
        total+=count;
        for(int i=0;i<count;++i){
            std::cin>>c;
            int dim=audit.test(c);
            full+=dim==cells;
            min_dim=std::min(min_dim,dim);
        }
        if(!std::cin)throw std::runtime_error("short input");
        std::cout<<cls<<" "<<place<<" "<<count<<" "<<full<<" "<<min_dim<<std::endl;
        if(full!=count)throw std::runtime_error("incomplete error span");
    }
    if(placements!=28 || total!=896)throw std::runtime_error("incorrect audit size");
}
