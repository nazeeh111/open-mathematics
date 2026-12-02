// c++ -O3 -std=c++17 eleven-degree-full.cpp -o full && ./full 11
#include "tournament_canonical.hpp"
#include <cstdlib>
#include <atomic>
#include <thread>
#include <iostream>
#include <set>
#include <optional>
using Rows=std::array<unsigned,11>;
using Paths=std::array<std::array<int,11>,11>;

std::vector<Graph> allBases(int size,bool central) {
    std::vector<Graph> parents(1);
    for(int n=1;n<=size;++n) {
        std::set<std::uint64_t> seen;
        std::vector<Graph> next;
        for(const auto& parent:parents) for(unsigned mask=0;mask<(1u<<(n-1));++mask) {
            auto g=parent;
            g[n-1]=mask;
            for(int i=0;i<n-1;++i) if(!(mask>>i&1)) g[i]|=1u<<(n-1);
            bool eligible=true;
            if(central) for(int v=0;v<n;++v)
                if(pop(g[v])>6 || pop(g[v])+size-n<2) eligible=false;
            if(eligible && seen.insert(canonical(g,n)).second) next.push_back(g);
        }
        parents=std::move(next);
    }
    return parents;
}

Paths pathMatrix(const Rows& h,int n) {
    Paths paths{};
    auto visit=[&](auto&& self,int start,int last,unsigned free)->void {
        for(unsigned bits=h[last]&free;bits;bits&=bits-1) {
            int v=__builtin_ctz(bits);
            ++paths[start][v];
            self(self,start,v,free^(1u<<v));
        }
    };
    for(int i=0;i<n;++i) visit(visit,i,i,((1u<<n)-1)^(1u<<i));
    return paths;
}

// For the N-2 vertex base, tabulate the two path fragments on
// opposite sides of the middle vertex. A fragment can be a singleton.
struct Fragments {
    using Range=std::array<int,9>;
    using Small=std::array<Range,9>;
    std::array<std::array<Small,9>,9> pairs{};
    Small base{};
    int m;

    Fragments(const Graph& g,int n):m(n) {
        unsigned all=(1u<<m)-1;
        std::array<Small,512> suffix{};
        for(unsigned set=1;set<=all;++set) for(unsigned vs=set;vs;vs&=vs-1) {
            int v=__builtin_ctz(vs);
            auto& ends=suffix[set][v];
            ends[v]=1;
            for(unsigned bs=g[v]&set;bs;bs&=bs-1) {
                const auto& tail=suffix[set^(1u<<v)][__builtin_ctz(bs)];
                for(int j=0;j<9;++j) ends[j]+=tail[j];
            }
        }
        base=suffix[all];
        auto visit=[&](auto&& self,int start,int last,unsigned free)->void {
            for(unsigned bs=free;bs;bs&=bs-1) {
                int j=__builtin_ctz(bs);
                auto& target=pairs[last][j][start];
                const auto& tail=suffix[free][j];
                for(int v=0;v<9;++v) target[v]+=tail[v];
            }
            if(pop(free)>1) for(unsigned bs=g[last]&free;bs;bs&=bs-1) {
                int j=__builtin_ctz(bs);
                self(self,start,j,free^(1u<<j));
            }
        };
        for(int v=0;v<m;++v) visit(visit,v,v,all^(1u<<v));
    }

    Paths add(unsigned y) const {
        unsigned other=((1u<<m)-1)^y;
        Small augmented=base;
        Paths p{};
        for(unsigned bs=other;bs;bs&=bs-1) {
            int i=__builtin_ctz(bs);
            for(int u=0;u<m;++u) p[u][m]+=base[u][i];
            for(unsigned js=y;js;js&=js-1) {
                const Small& both=pairs[i][__builtin_ctz(js)];
                for(int u=0;u<9;++u) for(int v=0;v<9;++v)
                    augmented[u][v]+=both[u][v];
            }
        }
        for(unsigned js=y;js;js&=js-1) {
            int j=__builtin_ctz(js);
            for(int v=0;v<m;++v) p[m][v]+=base[j][v];
        }
        for(int u=0;u<m;++u) for(int v=0;v<m;++v)
            if(u!=v) p[u][v]=augmented[u][v];
        return p;
    }
};

bool cyclic(const Rows& h,unsigned subset) {
    for(unsigned a=subset;a;a&=a-1) {
        int i=__builtin_ctz(a);
        unsigned predecessors=subset&~(h[i]|(1u<<i));
        for(unsigned b=subset&h[i];b;b&=b-1)
            if(h[__builtin_ctz(b)]&predecessors) return true;
    }
    return false;
}

bool shortcutRequirements(const Rows& h,int n,unsigned& out,unsigned& in) {
    for(int u=0;u<n;++u) for(unsigned bits=h[u];bits;bits&=bits-1) {
        int v=__builtin_ctz(bits);
        if(!(h[u]&~h[v]&~(1u<<v)) && (h[v]&~h[u]&~(1u<<u))) {
            in|=1u<<u;
            out|=1u<<v;
        }
    }
    return !(out&in);
}

bool incidentDescent(const Paths& p,const std::array<int,11>& sums,int n,unsigned mask) {
    for(int i=0;i<n;++i) {
        int difference=sums[i];
        for(unsigned s=mask;s;s&=s-1) {
            int j=__builtin_ctz(s);
            difference-=p[i][j]+p[j][i];
        }
        if((mask>>i&1)?difference>0:difference<0) return true;
    }
    return false;
}

struct Census {
    unsigned long long middle=0,proto=0,checked=0,incident=0,other=0;
};

Census scan(const std::vector<Graph>& bases,int n,int stride,bool verify,bool central,
            std::atomic<unsigned>& cursor) {
    unsigned long long middle=0,proto=0,checked=0,incident=0,other=0;
    unsigned baseAll=(1u<<(n-2))-1, midAll=(1u<<(n-1))-1;
    for(;;) {
        unsigned index=cursor.fetch_add(stride);
        if(index>=bases.size()) break;
        if(stride==1 && index && index%16384==0) std::cerr<<"bases assigned "<<index<<std::endl;
        const auto& g=bases[index];
        std::optional<Fragments> fragments;
        for(unsigned y=0;y<=baseAll;++y) {
            int dy=pop(y);
            if(dy<(central?3:2) || dy>(n-2)/2) continue;
            Rows h{};
            h[n-2]=y;
            bool eligible=true;
            std::array<int,11> degrees{};
            for(int v=0;v<n-2;++v) {
                h[v]=g[v]|((y>>v&1)?0:1u<<(n-2));
                degrees[v]=pop(h[v]);
                if(degrees[v]<dy || degrees[v]>(central?6:n-4)) {eligible=false;break;}
            }
            if(!eligible) continue;
            degrees[n-2]=dy;
            ++middle;
            unsigned forcedOut=0,forcedIn=0;
            if(!shortcutRequirements(h,n-1,forcedOut,forcedIn)) continue;
            for(int v=0;v<n-1;++v) {
                if(!cyclic(h,h[v])) forcedIn|=1u<<v;
                if(!cyclic(h,midAll^(h[v]|(1u<<v)))) forcedOut|=1u<<v;
            }
            if(forcedIn&forcedOut) continue;
            ++proto;
            Paths p{}; std::array<int,11> sums{}; bool ready=false;
            for(int dx=central?4:3;dx<=std::min(central?4:(n-1)/2,dy+1);++dx) {
                unsigned out=forcedOut,in=forcedIn;
                for(int i=0;i<n-1;++i) {
                    if(degrees[i]==(central?6:n-4)) out|=1u<<i;
                    if(degrees[i]==dx-1) in|=1u<<i;
                }
                if(out&in || pop(out)>dx || n-1-pop(in)<dx) continue;
                unsigned free=midAll^(out|in);
                for(unsigned s=free;;s=(s-1)&free) {
                    unsigned x=s|out;
                    if(pop(x)==dx && cyclic(h,x) && cyclic(h,midAll^x)) {
                        ++checked;
                        if(!ready) {
                            if(!fragments) fragments.emplace(g,n-2);
                            p=fragments->add(y);
                            if(verify && p!=pathMatrix(h,n-1)) {
                                std::cerr<<"path matrix mismatch"<<std::endl; std::exit(1);
                            }
                            for(int i=0;i<n-1;++i) for(int j=0;j<n-1;++j) sums[i]+=p[i][j];
                            ready=true;
                        }
                        if(incidentDescent(p,sums,n-1,x)) ++incident;
                        else {
                            auto full=h; full[n-1]=x;
                            for(int i=0;i<n-1;++i) if(!(x>>i&1)) full[i]|=1u<<(n-1);
                            auto all=pathMatrix(full,n);
                            bool found=false;
                            for(int i=0;i<n;++i) for(unsigned b=full[i];b;b&=b-1) {
                                int j=__builtin_ctz(b);
                                if(all[i][j]-1<all[j][i]) found=true;
                            }
                            if(!found) {
                                std::cerr<<"candidate masks";
                                for(int i=0;i<n;++i) std::cerr<<' '<<full[i];
                                std::cerr<<std::endl; std::exit(1);
                            }
                            ++other;
                        }
                    }
                    if(!s) break;
                }
            }
        }
    }
    return {middle,proto,checked,incident,other};
}

int main(int argc,char** argv) {
    int n=argc>1?atoi(argv[1]):11;
    int workers=argc>2?atoi(argv[2]):1;
    int stride=argc>3?atoi(argv[3]):1;
    bool verify=argc>4 && atoi(argv[4]);
    if((n!=10 && n!=11) || stride<1 || workers<1 || workers>32) return 2;
    bool central=argc>5 && atoi(argv[5]);
    if(central && n!=11) return 2;
    auto bases=allBases(n-2,central);
    std::cout<<"order "<<n<<" base_types "<<bases.size()<<" stride "<<stride<<" central "<<central<<std::endl;
    std::vector<std::thread> pool;
    std::vector<Census> results(workers);
    std::atomic<unsigned> cursor{0};
    for(int w=0;w<workers;++w) pool.emplace_back([&,w]{
        results[w]=scan(bases,n,stride,verify,central,cursor);
    });
    for(auto& worker:pool) worker.join();
    Census total;
    for(auto part:results) {
        total.middle+=part.middle; total.proto+=part.proto; total.checked+=part.checked;
        total.incident+=part.incident; total.other+=part.other;
    }
    std::cout<<"minimum_middle_extensions "<<total.middle<<"\nconsistent_constraints "<<total.proto
             <<"\nlast_extensions_checked "<<total.checked<<"\napex_descent "<<total.incident
             <<"\nother_edge_descent "<<total.other<<'\n';
}
