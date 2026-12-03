// Four binary stabilizer branches coupled to a ternary graph rectangle.
#define main alt_seed_reused_entry_point
#include "alt_seed.cpp"
#undef main
#include <numeric>
#include <unordered_set>

constexpr int BINARY4=512, PHASE4=9;
using Frame=std::array<int,4>; // Z0, Z1, X0, X1
struct Local {
    std::array<int,64> b{};
    std::array<int,729> t{};
    std::array<V,729> x{};
    V normal{};
    int flips=0;
};

Code random_rank_five(std::mt19937& rng){
    std::uniform_int_distribution<int> draw(1,16383);
    Code basis, group{0};
    for(int tries=0;basis.size()<5 && tries<2500;++tries){
        const int p=draw(rng);
        if(!commutes(p,basis))continue;
        if(std::any_of(group.begin(),group.end(),[&](int s){return weight(p^s)<4;}))continue;
        basis.push_back(p);
        int n=group.size();
        for(int i=0;i<n;++i)group.push_back(group[i]^p);
    }
    return basis.size()==5?basis:Code{};
}
bool blocker(const Code& code){
    const auto group=span(code);
    Code weight4;
    for(int p:group)if(weight(p)==4) weight4.push_back(p);
    for(int a:weight4)for(int b:weight4){
        if(a==b || weight(a^b)!=4)continue;
        for(int c:weight4)
            if(weight(a^c)==4 && weight(b^c)==4 && weight(a^b^c)==4)return true;
    }
    return false;
}
int binary_four(const Code& code,const Frame& frame,int p){
    int u=0;
    for(int i=0;i<5;++i)u|=bracket(code[i],p)<<(2+i);
    return (u<<2)|(bracket(frame[0],p)<<2)|(bracket(frame[1],p)<<3)
          |bracket(frame[2],p)|(bracket(frame[3],p)<<1);
}
std::vector<Frame> frames(const Code& code){
    const auto subgroup=span(code);
    std::array<bool,16384> seen{};
    Code normal;
    for(int p=1;p<16384;++p){
        if(seen[p]||!commutes(p,code))continue;
        for(int x:subgroup)seen[p^x]=true;
        if(std::find(subgroup.begin(),subgroup.end(),p)==subgroup.end())normal.push_back(p);
    }
    if(normal.size()!=15) std::abort();
    std::vector<Frame> out;
    for(int z:normal)for(int w:normal){
        if(z>=w||bracket(z,w)||z> (z^w)||w>(z^w)){
            // A coset representative for z+w need not be its direct XOR.
            if(z>=w||bracket(z,w)) continue;
        }
        int zplus=z^w;
        for(int q:subgroup)zplus=std::min(zplus,z^w^q);
        if(w>zplus) continue;
        Frame f={z,w,0,0};
        for(int x:normal){
            if(bracket(x,z)&&!bracket(x,w)&&!f[2])f[2]=x;
            if(!bracket(x,z)&&bracket(x,w)&&!f[3])f[3]=x;
        }
        if(!f[2]||!f[3])std::abort();
        if(bracket(f[2],f[3]))f[3]^=z;
        out.push_back(f);
    }
    if(out.size()!=15)std::abort();
    return out;
}
std::vector<Local> local_errors(const Code& code,const Frame& frame,const Graph& graph){
    std::vector<Local> all;
    for(const auto& s:triples()){
        Local row;
        for(int i=0;i<64;++i){
            const int e=binary_four(code,frame,local_pauli(s,i));
            row.b[i]=e;
            if(e<16 && (e>>2)) row.flips|=1<<(e>>2);
        }
        if(pc(row.flips)>1)return {};
        int count=0;
        for(int t=1;t<ternary;++t){
            auto x=decode(t);
            if(x[s[0]]||x[s[1]]||x[s[2]])continue;
            if(std::any_of(s.begin(),s.end(),[&](int i){return dot(x,graph[i]);}))continue;
            row.normal=x;++count;
        }
        if(count!=2)std::abort();
        std::array<bool,ternary> seen{};
        for(int j=0;j<729;++j){
            int rem=j;
            V x{},z{};
            for(int i:s){x[i]=rem%3;rem/=3;z[i]=rem%3;rem/=3;}
            row.x[j]=x;
            row.t[j]=ternary_quotient(graph,x,z);
            if(seen[row.t[j]])std::abort();
            seen[row.t[j]]=true;
        }
        all.push_back(row);
    }
    return all;
}
using Rectangle=std::array<int,2>;
std::vector<Rectangle> rectangles(const std::vector<Local>& cuts,std::mt19937& rng,int limit){
    std::array<std::array<bool,ternary>,4> member{};
    std::array<Code,4> allowed;
    for(int d=1;d<4;++d)for(int t=1;t<ternary;++t){
        auto c=decode(t);
        if(std::all_of(cuts.begin(),cuts.end(),[&](const Local& row){
            return !(row.flips&(1<<d))||dot(row.normal,c);
        })){
            member[d][t]=true;
            allowed[d].push_back(t);
        }
    }
    std::shuffle(allowed[1].begin(),allowed[1].end(),rng);
    std::shuffle(allowed[2].begin(),allowed[2].end(),rng);
    std::vector<Rectangle> out;
    for(int a:allowed[1])for(int b:allowed[2]){
        if(!member[3][add(a,b)]||!member[3][add(a,negate(b))])continue;
        out.push_back({a,b});
        if(int(out.size())==limit)return out;
    }
    return out;
}

struct Bare {int b,t;std::array<int,PHASE4> mask;};
int kadd(int a,int b){return (a%3+b%3)%3+3*((a/3+b/3)%3);}
int kminus(int a){return kadd(a,a);}
std::vector<Bare> bare(Rectangle rectangle){
    const auto [a,b]=rectangle;
    std::array<int,4> c={0,a,b,add(a,b)};
    std::vector<Bare> out;
    for(int d=0;d<4;++d)for(int k=0;k<4;++k){
        std::map<int,std::array<int,PHASE4>> supports;
        for(int phase=0;phase<PHASE4;++phase){
            std::map<int,std::array<int,3>> coefficients;
            for(int i=0;i<4;++i){
                const int j=i^d;
                const int delta=add(c[j],negate(c[i]));
                const int exponent=mod3(-((j&1)*(phase%3)+(j>>1)*(phase/3)));
                coefficients[delta][exponent]+=pc(k&i)%2?-1:1;
            }
            for(auto [t,count]:coefficients)
                if(count[0]!=count[1]||count[0]!=count[2])
                    for(int e=0;e<PHASE4;++e)
                        supports[t][e]|=1<<kadd(phase,kminus(e));
        }
        for(const auto& [t,mask]:supports) out.push_back({4*d+k,t,mask});
    }
    return out;
}
std::vector<uint16_t> differences(){
    std::vector<uint16_t> v(ternary*ternary);
    for(int q=0;q<ternary;++q){
        const int n=negate(q);
        for(int p=0;p<ternary;++p)v[p*ternary+q]=add(p,n);
    }
    return v;
}
std::vector<Label> compatible_four(const std::vector<Local>& cuts,Rectangle rectangle,
                                  const std::vector<uint16_t>& diff){
    std::vector<uint16_t> forbidden(BINARY4*ternary);
    const auto records=bare(rectangle);
    const auto c1=decode(rectangle[0]),c2=decode(rectangle[1]);
    for(const auto& cut:cuts){
        std::array<int,729> k{};
        for(int e=0;e<729;++e) k[e]=dot(c1,cut.x[e])+3*dot(c2,cut.x[e]);
        for(const auto& row:records){
            const auto* t=diff.data()+row.t*ternary;
            std::array<int,729> columns{},mask{};
            for(int e=0;e<729;++e){columns[e]=t[cut.t[e]];mask[e]=row.mask[k[e]];}
            for(const int b:cut.b){
                auto* shifted=forbidden.data()+(row.b^b)*ternary;
                for(int e=0;e<729;++e)shifted[columns[e]]|=mask[e];
            }
        }
    }
    std::vector<Label> out;
    for(int b=0;b<BINARY4;++b)for(int t=0;t<ternary;++t){
        const int m=forbidden[b*ternary+t];
        if(m==511)continue;
        for(int k=0;k<PHASE4;++k)if(!(m&(1<<k)))out.push_back({b,t,k});
    }
    return out;
}
int integer(Label a){return (a.b*ternary+a.t)*PHASE4+a.k;}
bool clique_four(const std::vector<Label>& options,std::vector<Label>& selected,int wanted,
                const std::unordered_set<int>& words,const std::vector<uint16_t>& diff){
    if(int(selected.size())==wanted)return true;
    for(size_t i=0;i<options.size();++i){
        if(options.size()-i<unsigned(wanted-selected.size()))return false;
        std::vector<Label> next;
        for(size_t j=i+1;j<options.size();++j) {
            const auto a=options[j],b=options[i];
            if(words.count(integer({a.b^b.b,diff[a.t*ternary+b.t],kadd(a.k,kminus(b.k))})))
                next.push_back(a);
        }
        selected.push_back(options[i]);
        if(clique_four(next,selected,wanted,words,diff))return true;
        selected.pop_back();
    }
    return false;
}

int main(int argc,char** argv){
    std::mt19937 rng(25);
    const auto catalog=graphs();
    const auto diff=differences();
    const int attempts=argc>1?std::atoi(argv[1]):100;
    int codes=0,blocked=0,good_frames=0,checked=0,largest=1,pairs=0;
    for(int attempt=0;attempt<attempts;++attempt){
        const auto code=random_rank_five(rng);
        if(code.empty())continue;
        ++codes;
        if(blocker(code)){++blocked;continue;}
        auto logical=frames(code);
        std::shuffle(logical.begin(),logical.end(),rng);
        V order={0,1,2,3,4,5,6};
        std::shuffle(order.begin(),order.end(),rng);
        Graph g{};
        for(int i=0;i<7;++i)for(int j=0;j<7;++j)g[i][j]=catalog[attempt%2][order[i]][order[j]];
        std::vector<Local> cuts;
        Frame frame{};
        for(const auto& f:logical){
            cuts=local_errors(code,f,g);
            if(!cuts.empty()){frame=f;break;}
        }
        if(cuts.empty())continue;
        ++good_frames;
        for(const auto rect:rectangles(cuts,rng,2)){
            const auto words=compatible_four(cuts,rect,diff);
            ++checked;
            if(checked==1 || (!words.empty() && !pairs)){
                std::printf("Seed attempt %d, class %d, rectangle %d %d, %zu compatible relatives\n",
                            attempt,attempt%2,rect[0],rect[1],words.size());
                std::printf("  code:");for(int p:code)std::printf(" %d",p);
                std::printf("; frame Z,Z,X,X:");for(int p:frame)std::printf(" %d",p);
                std::printf("; order:");for(int i:order)std::printf(" %d",i);
                std::printf("\n");std::fflush(stdout);
            }
            if(words.empty())continue;
            ++pairs;
            std::unordered_set<int> allowed;
            for(auto w:words)allowed.insert(integer(w));
            for(int n=largest+1;n<=6;++n){
                std::vector<Label> family{{0,0,0}};
                if(!clique_four(words,family,n,allowed,diff))break;
                largest=n;
                std::printf("Best %d at attempt %d, rectangle %d %d, %zu relatives\n",n,attempt,rect[0],rect[1],words.size());
                std::printf("  code:");for(int p:code)std::printf(" %d",p);
                std::printf("; frame:");for(int p:frame)std::printf(" %d",p);
                std::printf("; order:");for(int i:order)std::printf(" %d",i);
                std::printf("\n  quotient words:");for(auto a:family)std::printf(" (%d,%d,%d)",a.b,a.t,a.k);
                std::printf("\n");std::fflush(stdout);
                if(n==6)return 0;
            }
        }
    }
    std::printf("Rank-five codes %d, blockers %d, framed pairings %d, tested %d, pair-positive %d, best %d\n",
                codes,blocked,good_frames,checked,pairs,largest);
}
