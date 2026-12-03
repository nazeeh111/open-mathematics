// Stabilizer tensor seeds with a general seven-qubit two-dimensional code.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <map>
#include <sstream>
#include <cstdlib>
#include <fstream>
#include <random>
#include <string>
#include <vector>

constexpr int sites=7, ternary=2187, binary=256;
using Trip=std::array<int,3>;
using V=std::array<int,sites>;
using Graph=std::array<V,sites>;
using Code=std::vector<int>;
int pc(int w){return __builtin_popcount(unsigned(w));}
int bracket(int a,int b){return pc(((a&127)&(b>>7))^((b&127)&(a>>7)))%2;}
int weight(int a){return pc((a&127)|(a>>7));}
int mod3(int x){return (x%3+3)%3;}
int dot(const V& a,const V& b){int x=0;for(int i=0;i<sites;++i)x+=a[i]*b[i];return x%3;}
int encode(const V& a){int x=0;for(int i=6;i>=0;--i)x=3*x+a[i];return x;}
V decode(int a){V x{};for(int& i:x){i=a%3;a/=3;}return x;}
int add(int a,int b){
    int t=0, k=1;
    for(int i=0;i<sites;++i){t+=k*((a%3+b%3)%3);a/=3;b/=3;k*=3;}
    return t;
}
int negate(int a){return add(a,a);}
bool commutes(int p,const Code& basis){return std::all_of(basis.begin(),basis.end(),
                                      [&](int g){return bracket(p,g)==0;});}
Code random_code(std::mt19937& rng){
    std::uniform_int_distribution<int> draw(1,16383);
    Code basis, span{0};
    for(int attempts=0;basis.size()<6 && attempts<6000;++attempts){
        const int p=draw(rng);
        if(!commutes(p,basis)) continue;
        if(std::any_of(span.begin(),span.end(),[&](int s){return weight(p^s)<4;})) continue;
        basis.push_back(p);
        int n=span.size();
        for(int i=0;i<n;++i)span.push_back(span[i]^p);
    }
    return basis.size()==6?basis:Code{};
}
Code span(const Code& basis){
    Code out{0};
    for(int g:basis){
        int n=out.size();
        for(int i=0;i<n;++i)out.push_back(out[i]^g);
    }
    return out;
}
std::array<int,8> spectrum(const Code& basis){
    std::array<int,8> r{};
    for(int p:span(basis)) ++r[weight(p)];
    return r;
}
std::vector<Graph> graphs(){
    std::ifstream in("seed_inputs.txt");
    std::string line;
    std::vector<Graph> out;
    while(std::getline(in,line)){
        if(line.empty() || line[0]=='#') continue;
        std::istringstream row(line);
        int graph_class, placement;
        std::string upper;
        if(!(row>>graph_class>>placement>>upper) || upper.size()!=21) std::abort();
        if(placement!=0) continue;
        Graph g{};
        int p=0;
        for(int i=0;i<sites;++i)for(int j=i+1;j<sites;++j)
            g[j][i]=g[i][j]=upper[p++]-'0';
        out.push_back(g);
    }
    if(out.size()!=2) std::abort();
    return out;
}
std::vector<Trip> triples(){
    std::vector<Trip> out;
    for(int i=0;i<sites;++i)for(int j=i+1;j<sites;++j)for(int k=j+1;k<sites;++k)
        out.push_back({i,j,k});
    return out;
}
int local_pauli(const Trip& s,int label){
    int p=0;
    for(int i:s){p|=(label&1)<<i;p|=((label>>1)&1)<<(i+7);label>>=2;}
    return p;
}
int ternary_quotient(const Graph& g,const V& x,const V& z){
    V t=z;
    for(int i=0;i<sites;++i)t[i]=mod3(t[i]-dot(g[i],x));
    return encode(t);
}
struct Check {
    std::array<int,64> binary_labels;
    std::array<int,729> t;
    std::array<V,729> x;
    V normal;
    bool flips;
};
int encode_binary(const Code& code,int logical_z,int logical_x,int p){
    int q=0;
    for(int i=0;i<6;++i) q|=bracket(code[i],p)<<(i+1);
    return q|(bracket(logical_z,p)<<7)|bracket(logical_x,p);
}
std::vector<Check> checks(const Code& code,int lz,int lx,const Graph& graph){
    std::vector<Check> all;
    for(auto s:triples()){
        Check check{};
        for(int i=0;i<64;++i){
            int q=encode_binary(code,lz,lx,local_pauli(s,i));
            check.binary_labels[i]=q;
            check.flips|=(q>>1)==64;
        }
        int count=0;
        for(int i=1;i<ternary;++i){
            auto x=decode(i);
            if(x[s[0]]||x[s[1]]||x[s[2]]) continue;
            if(std::any_of(s.begin(),s.end(),[&](int site){return dot(x,graph[site])!=0;})) continue;
            check.normal=x;++count;
        }
        if(count!=2) std::abort();
        std::array<bool,ternary> seen{};
        for(int a=0;a<729;++a){
            int rem=a;
            V x{},z{};
            for(int i:s){x[i]=rem%3;rem/=3;z[i]=rem%3;rem/=3;}
            check.x[a]=x;
            int t=ternary_quotient(graph,x,z);
            if(seen[t]) std::abort();
            seen[t]=true;
            check.t[a]=t;
        }
        all.push_back(check);
    }
    return all;
}
std::vector<int> valid_selectors(const std::vector<Check>& cuts){
    std::vector<int> out;
    for(int t=1;t<ternary;++t){
        auto c=decode(t);
        if(std::all_of(cuts.begin(),cuts.end(),[&](const Check& check){
            return !check.flips||dot(c,check.normal)!=0;
        })) out.push_back(t);
    }
    return out;
}
struct Label {int b,t,k;};
std::vector<Label> compatible(const std::vector<Check>& cuts,int selector){
    std::vector<uint8_t> forbidden(binary*ternary);
    const auto c=decode(selector);
    for(const auto& check:cuts){
        std::array<int,729> t{},plus{},minus{},mask{};
        for(int j=0;j<729;++j){
            t[j]=negate(check.t[j]);
            plus[j]=add(t[j],selector);minus[j]=add(t[j],negate(selector));
            mask[j]=7^(1<<mod3(-dot(check.x[j],c)));
        }
        for(const int b:check.binary_labels){
            auto* p=forbidden.data()+b*ternary;
            auto* q=forbidden.data()+(b^1)*ternary;
            auto* f=forbidden.data()+((b^128)&~1)*ternary;
            auto* h=forbidden.data()+((b^128)|1)*ternary;
            for(int j=0;j<729;++j){
                p[t[j]]=7;
                q[t[j]]|=mask[j];
                f[plus[j]]=f[minus[j]]=h[plus[j]]=h[minus[j]]=7;
            }
        }
    }
    std::vector<Label> out;
    for(int b=0;b<binary;++b)for(int t=0;t<ternary;++t)
        for(int k=0;k<3;++k)if(!(forbidden[b*ternary+t]&(1<<k))) out.push_back({b,t,k});
    return out;
}
bool same(Label a,Label b){return a.b==b.b && a.t==b.t && a.k==b.k;}
Label difference(Label a,Label b){return {a.b^b.b,add(a.t,negate(b.t)),mod3(a.k-b.k)};}
bool close(const std::vector<Label>& words,Label delta){
    return std::any_of(words.begin(),words.end(),[&](Label a){return same(a,delta);});
}
bool clique(const std::vector<Label>& options,std::vector<Label>& selected,
            const std::vector<Label>& words,int wanted){
    if(int(selected.size())==wanted)return true;
    for(size_t i=0;i<options.size();++i){
        if(options.size()-i < unsigned(wanted-selected.size()))return false;
        std::vector<Label> reduced;
        for(size_t j=i+1;j<options.size();++j)if(close(words,difference(options[j],options[i])))
            reduced.push_back(options[j]);
        selected.push_back(options[i]);
        if(clique(reduced,selected,words,wanted))return true;
        selected.pop_back();
    }
    return false;
}
int fixed_pairing(const Graph& g0){
    constexpr V order={1,2,6,3,4,5,0};
    Graph g{};
    for(int i=0;i<7;++i)for(int j=0;j<7;++j)g[i][j]=g0[order[i]][order[j]];
    const Code code{843,2213,6034,3353,425,6387};
    auto cuts=checks(code,7160,11948,g);
    auto valid=valid_selectors(cuts);
    std::map<size_t,int> hist;
    int largest=1;
    int positive=0;
    for(int c:valid){
        const auto words=compatible(cuts,c);
        ++hist[words.size()];
        if(words.empty())continue;
        ++positive;
        for(int n=largest+1;n<=5;++n){
            std::vector<Label> family{{0,0,0}};
            if(!clique(words,family,words,n))break;
            largest=n;
            std::printf("fixed maximum improved to %d at selector %d\n",n,c);
            std::fflush(stdout);
        }
    }
    const int flips=std::count_if(cuts.begin(),cuts.end(),[](const auto& cut){return cut.flips;});
    std::printf("Fixed pairing flip triples %d, admissible selectors %zu, pair-positive %d, largest %d\n",
                flips,valid.size(),positive,largest);
    for(auto [n,m]:hist)std::printf("%zu relative labels: %d selectors\n",n,m);
    return 0;
}
int main(int argc,char** argv){
    std::mt19937 rng(25);
    const auto catalog=graphs();
    if(argc==2 && std::string(argv[1])=="--fixed") return fixed_pairing(catalog[0]);
    int code_count=0, admissible=0, tested=0, unique=0,best=1;
    const int attempts=argc>1?std::atoi(argv[1]):100;
    for(int attempt=0;attempt<attempts;++attempt){
        const auto code=random_code(rng);
        if(code.empty())continue;
        auto profile=spectrum(code);
        if(profile==std::array<int,8>{1,0,0,0,21,0,42,0})continue;
        ++unique;
        const auto subspace=span(code);
        std::vector<int> logically_nontrivial;
        for(int p=1;p<16384;++p)if(commutes(p,code)&&
                std::find(subspace.begin(),subspace.end(),p)==subspace.end())
            logically_nontrivial.push_back(p);
        if(logically_nontrivial.size()!=192)std::abort();
        std::shuffle(logically_nontrivial.begin(),logically_nontrivial.end(),rng);
        auto lz=logically_nontrivial.front();
        auto lx=*std::find_if(logically_nontrivial.begin(),logically_nontrivial.end(),
                             [&](int p){return bracket(p,lz)!=0;});
        auto graph=catalog[attempt%2];
        V order={0,1,2,3,4,5,6};
        std::shuffle(order.begin(),order.end(),rng);
        Graph g{};
        for(int i=0;i<7;++i)for(int j=0;j<7;++j)g[i][j]=graph[order[i]][order[j]];
        auto cuts=checks(code,lz,lx,g);
        auto valid=valid_selectors(cuts);
        if(valid.empty())continue;
        ++code_count;
        admissible+=valid.size();
        std::shuffle(valid.begin(),valid.end(),rng);
        for(size_t ci=0;ci<std::min<size_t>(valid.size(),6);++ci){
            const int selector=valid[ci];
            const auto available=compatible(cuts,selector);
            ++tested;
            if(available.empty())continue;
            std::vector<Label> family{{0,0,0}};
            for(int n=best+1;n<=5;++n){
                auto words=family;
                if(!clique(available,words,available,n))break;
                best=n;
                std::printf("Best %d; attempt %d, class %d, selector %d, options %zu\n",best,attempt,attempt%2,selector,available.size());
                std::printf("  code:");for(int p:code)std::printf(" %d",p);
                std::printf("; logical Z %d X %d; graph order:",lz,lx);
                for(int i:order)std::printf(" %d",i);
                std::printf("\n  binary spectrum:");for(int w:profile)std::printf(" %d",w);
                std::printf("\n  quotient words:");for(auto w:words)std::printf(" (%d,%d,%d)",w.b,w.t,w.k);
                std::printf("\n");std::fflush(stdout);
                if(best==5)return 0;
            }
        }
    }
    std::printf("Codes %d, admissible pairings %d, admissible selectors %d, tested %d, best %d\n",
                unique,code_count,admissible,tested,best);
    return 0;
}
