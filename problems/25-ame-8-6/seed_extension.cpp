// Exact three-site Pauli error space of the seven-quhex seed of Shi et al.
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <map>
#include <stdexcept>
#include <vector>

constexpr int q=2187, n=128*q;
constexpr std::array<int,7> published={1,2,1,0,0,0,0};
constexpr std::array<int,3> gen={29,39,78};
int wt(int a){return __builtin_popcount((unsigned)a);}
int qadd(int a,int b){
    int result=0, power=1;
    for(int i=0;i<7;++i){result+=power*((a%3+b%3)%3);a/=3;b/=3;power*=3;}
    return result;
}
int enc(const std::array<int,7>& a){
    int out=0;
    for(int i=6;i>=0;--i)out=3*out+a[i];
    return out;
}
struct Shift {int bit,trit,phase;};
struct Audit {
    std::vector<uint8_t> phases=std::vector<uint8_t>(n);
    std::array<int,128> syndrome{};
    std::array<Shift,7*36> actions{};
    std::array<int,q> next_trit{};
    explicit Audit(const std::array<int,7>& c){
        std::vector<int> span{0};
        for(int v:gen){auto copy=span;for(int x:copy)span.push_back(x^v);}
        std::array<bool,128> seen{};
        for(int x:span)seen[x]=true;
        for(int v:{127,1,2,4,8,16,32,64}){
            if(seen[v])continue;
            int label=int(span.size()/8);
            auto copy=span;
            for(int x:copy){seen[x^v]=true;syndrome[x^v]=syndrome[x]^label;span.push_back(x^v);}
        }
        if(span.size()!=128 || syndrome[127]!=1)throw std::runtime_error("coset section");
        for(int t=0;t<q;++t)next_trit[t]=qadd(t,enc(c));
        for(int i=0;i<7;++i)for(int u=0;u<2;++u)for(int v=0;v<2;++v)
        for(int a=0;a<3;++a)for(int b=0;b<3;++b){
            int z=0;
            for(int j=0;j<3;++j)z|=(v*((gen[j]>>i)&1))<<j;
            std::array<int,7> h{};
            for(int j=0;j<7;++j){
                int dist=(j-i+7)%7;
                h[j]=(3+(j==i?b:0)-(dist>=2&&dist<=5?a:0))%3;
            }
            actions[36*i+18*u+9*v+3*a+b]={8*syndrome[u<<i]+z,enc(h),(3*v+12-2*a*c[i])%6};
        }
    }
    int next(int i)const{return ((i/q)^8)*q+next_trit[i%q];}
    void fill(){
        for(int i=0;i<7;++i)for(int j=i+1;j<7;++j)for(int k=j+1;k<7;++k)
        for(int x=0;x<36;++x)for(int y=0;y<36;++y){
            auto a=actions[i*36+x],b=actions[j*36+y];
            int base=qadd(a.trit,b.trit);
            for(int z=0;z<36;++z){
                auto d=actions[k*36+z];
                int v=((a.bit^b.bit^d.bit)*q)+qadd(base,d.trit);
                phases[v]|=uint8_t(1<<((a.phase+b.phase+d.phase)%6));
            }
        }
    }
    std::pair<int,int> peel() const {
        std::vector<bool> reached(n);
        for(int i=0;i<n;++i)if(wt(phases[i])>=2){reached[i]=true;reached[next(i)]=true;}
        int initial=int(std::count(reached.begin(),reached.end(),true));
        for(int step=0;step<6;++step){
            auto added=reached;
            for(int i=0;i<n;++i)if(phases[i]&&(reached[i]||reached[next(i)]))
                added[i]=added[next(i)]=true;
            if(added==reached)break;
            reached.swap(added);
        }
        return {initial,int(std::count(reached.begin(),reached.end(),true))};
    }
    void report(){
        std::map<int,int> component_sizes;
        std::vector<bool> seen(n);
        std::map<int,int> edge_counts;
        for(int start=0;start<n;++start)if(!seen[start]){
            int nodes[6],v=start;
            for(int k=0;k<6;++k){nodes[k]=v;seen[v]=true;v=next(v);}
            if(v!=start)throw std::runtime_error("wrong orbit");
            for(int node:nodes)++edge_counts[wt(phases[node])];
            auto component=[&](int first){
                bool valid=true; int length=1, turns=0,i=first;
                while(phases[nodes[i]]){
                    const int m=phases[nodes[i]];
                    if(wt(m)!=1)valid=false;
                    turns+=3+__builtin_ctz((unsigned)m);
                    i=(i+1)%6;
                    if(i==first){if(turns%6)valid=false;break;}
                    ++length;
                }
                if(valid)++component_sizes[length];
            };
            bool whole=true;
            for(int k=0;k<6;++k)if(!phases[nodes[k]]){whole=false;component((k+1)%6);}
            if(whole)component(0);
        }
        auto [initial,final]=peel();
        std::printf("individual vectors spanned: %d initially, %d after propagation\n", initial, final);
        for(auto [e,m]:edge_counts)std::printf("%d relative phases: %d edges\n",e,m);
        int dim=0;
        for(auto [size,m]:component_sizes){std::printf("size %d: %d free components\n",size,m);dim+=m;}
        std::printf("compatible ambient dimension %d of %d\n",dim,n);
    }
};
int main(){
    Audit sample(published);
    sample.fill();
    sample.report();
    if(sample.peel()!=std::make_pair(279924,n))throw std::runtime_error("seed check");
    constexpr std::array<int,7> h={0,0,1,0,0,-1,1};
    int tested=0, full=0;
    std::map<int,int> counts;
    for(int k=0;k<q;++k){
        std::array<int,7> c{};
        int digits=k;
        for(int& x:c){x=digits%3;digits/=3;}
        bool valid=true;
        for(int t=0;t<7;++t){
            int dot=0;
            for(int j=0;j<7;++j)dot+=c[j]*h[(j-t+7)%7];
            if(dot%3==0)valid=false;
        }
        if(!valid)continue;
        Audit audit(c);
        audit.fill();
        auto [initial,final]=audit.peel();
        ++tested;
        full+=final==n;
        ++counts[final];
    }
    if(tested!=128 || full!=128)throw std::runtime_error("selector check");
    std::printf("Fano-admissible selectors: %d; fully spanned: %d\n",tested,full);
    for(auto [dim,count]:counts)std::printf("at least %d individually spanned: %d selectors\n",dim,count);
}
